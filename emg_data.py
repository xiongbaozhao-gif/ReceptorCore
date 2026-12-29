"""Acquire actual NinaPro DB6 sessions and extract causal EMG features.

The public MAT mirror is accessed by validated HTTP ranges. Large accelerometer
variables are skipped. Inputs contain four-band trailing 200 ms log-RMS; the
causal IIR state depends only on past signal. Labels, prompts, trial IDs, session
IDs and future normalization never enter these features.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import io
import json
import os
from pathlib import Path
import re
import struct
import sys
import time
from urllib.parse import urlencode
from urllib.request import Request, urlopen
import zlib

import numpy as np
import scipy
from scipy.io import loadmat
from scipy.signal import butter, sosfilt

ROOT = Path(__file__).resolve().parent
API = "https://api.kaggle.com/v1/datasets/download/samirrana00/ninapro-db6"
OFFICIAL = "https://ninapro.hevs.ch/instructions/DB6.html"
BANDS = ((20, 450), (20, 80), (80, 160), (160, 400))
RAW_CODES = np.array([0, 1, 3, 4, 6, 9, 10, 11], dtype=np.int64)
KEEP = {"emg", "stimulus", "restimulus", "repetition", "rerepetition", "subj", "time", "daytesting"}


def write_json(path: Path, payload: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(payload, ensure_ascii=False, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    os.replace(temp, path)


class RangeReader:
    block = 8 << 20
    probe = 65536

    def __init__(self, source_path: str):
        self.source_path = source_path
        self.url = API + "?" + urlencode({"filename": source_path, "raw": "true"})
        self.location = self.url
        self.size = None
        self.etag = None
        self.transferred = 0
        self.calls = 0
        self.start = 0
        self.buf = b""

    def _get(self, start: int, stop: int) -> bytes:
        for attempt in range(4):
            try:
                request = Request(self.location, headers={"Range": f"bytes={start}-{stop-1}", "Accept-Encoding": "identity"})
                with urlopen(request, timeout=60) as response:
                    self.calls += 1
                    if response.status != 206:
                        raise IOError(f"Expected HTTP 206, got {response.status}")
                    match = re.fullmatch(r"bytes (\d+)-(\d+)/(\d+)", response.headers.get("Content-Range", ""))
                    if not match:
                        raise IOError("Missing valid Content-Range")
                    first, last, size = map(int, match.groups())
                    if first != start or last+1 != min(size, stop) or self.size not in (None, size):
                        raise IOError("Response byte range does not match request")
                    etag = response.headers.get("ETag")
                    if self.etag and etag and self.etag != etag:
                        raise IOError("Remote file changed during transfer")
                    body = response.read(last-first+2)
                    if len(body) != last-first+1:
                        raise IOError("Truncated or oversized range response")
                    self.size = size
                    self.etag = etag or self.etag
                    self.location = response.url
                    self.transferred += len(body)
                    if len(body) > 1<<20:
                        print(json.dumps({"event":"fetch_progress", "source":self.source_path,
                                          "transferred_bytes":self.transferred}),flush=True)
                    return body
            except Exception:
                if attempt == 3:
                    raise
                self.location = self.url
                time.sleep(0.5 * 2**attempt)
        raise AssertionError("unreachable")

    def read(self, offset: int, count: int) -> bytes:
        if not 0 < count <= self.block:
            raise ValueError("invalid range read length")
        end = offset + count
        if self.size is not None:
            end = min(end, self.size)
        old_end = self.start + len(self.buf)
        if self.start <= offset < old_end:
            data = self.buf[offset-self.start:end-self.start]
            if end <= old_end:
                return data
            offset = old_end
        else:
            data = b""
        if end > offset:
            self.start = offset
            self.buf = self._get(offset, max(offset+self.probe, end))
            data += self.buf[:end-offset]
        return data


def mat_variable_name(buf: bytes, kind: int, endian: str) -> str:
    if kind == 15:
        buf = zlib.decompressobj().decompress(buf[8:], 1024)
    if struct.unpack_from(endian+"I", buf, 0)[0] != 14:
        raise ValueError("Expected MATLAB miMATRIX")
    position = 8
    for _ in range(2):
        _, size = struct.unpack_from(endian+"II", buf, position)
        position += 8 + ((size+7)//8)*8
    tag, size = struct.unpack_from(endian+"II", buf, position)
    if tag > 65535:
        size = struct.unpack_from(endian+"HH", buf, position)[1]
        position += 4
    else:
        position += 8
    if not 0 < size <= 128 or position+size > len(buf):
        raise ValueError("Invalid MATLAB array name")
    return buf[position:position+size].decode("ascii")


def fetch_session(subject: int, day: int, acquisition: int, directory: Path) -> tuple[io.BytesIO, dict]:
    part = "a" if day <= 3 else "b"
    tag = f"S{subject}_D{day}_T{acquisition}"
    source = f"DB6_s{subject}_{part}/{tag}.mat"
    directory.mkdir(parents=True, exist_ok=True)
    source_meta = directory / f"{tag}.source.json"
    reader = RangeReader(source)
    header = reader.read(0, 128)
    if len(header) != 128 or not header.startswith(b"MATLAB 5.0") or header[126:128] not in (b"IM", b"MI"):
        raise ValueError("Source is not a MATLAB v5 data file")
    endian = "<" if header[126:128] == b"IM" else ">"
    out = io.BytesIO()
    kept, skipped = [], []
    try:
        out.write(header)
        position = 128
        while position < reader.size:
            prefix = reader.read(position, 4096)
            kind, count = struct.unpack_from(endian+"II", prefix)
            if kind not in (14, 15) or count <= 0:
                raise ValueError(f"Invalid MATLAB variable tag at {position}")
            span = 8 + (count if kind == 15 else ((count+7)//8)*8)
            if position + span > reader.size:
                raise ValueError("MATLAB variable exceeds source length")
            name = mat_variable_name(prefix, kind, endian)
            if name in KEEP:
                kept.append(name)
                done = min(span, len(prefix))
                out.write(prefix[:done])
                while done < span:
                    take = min(reader.block, span-done)
                    payload = reader.read(position+done, take)
                    if len(payload) != take:
                        raise IOError(f"Incomplete MATLAB variable {name}")
                    if out.tell()+len(payload) > 256*(1<<20):
                        raise MemoryError("Selected MAT variables exceed the 256 MiB per-session buffer limit")
                    out.write(payload)
                    done += take
            else:
                skipped.append(name)
            position += span
        if not {"emg", "stimulus", "restimulus"}.issubset(kept):
            raise ValueError(f"Essential arrays missing: {kept}")
    except Exception:
        out.close()
        raise
    metadata = {"session_id": tag, "official_documentation": OFFICIAL,
                "public_mirror": API, "mirror_source_path": source,
                "official_archive": f"https://ninapro.hevs.ch/files/DB6_Preproc/DB6_s{subject}_{part}.zip",
                "source_bytes": reader.size, "transferred_bytes": reader.transferred,
                "selected_mat_buffer_bytes": out.tell(), "http_range_requests": reader.calls,
                "raw_storage": "memory buffer only; no raw MAT written to workspace",
                "kept_variables": kept, "skipped_variables": skipped,
                "mat_header": header[:116].decode("ascii", errors="replace").strip()}
    write_json(source_meta, metadata)
    out.seek(0)
    return out, metadata


def map_labels(values: np.ndarray) -> np.ndarray:
    values = values.reshape(-1)
    if not set(np.unique(values)).issubset(set(RAW_CODES)):
        raise ValueError(f"Unexpected raw gesture codes: {np.unique(values)}")
    return (np.searchsorted(RAW_CODES, values)-1).astype(np.int8)


def extract_session(mat: io.BytesIO, source: dict, destination: Path, step_ms: int = 200) -> dict:
    if step_ms != 200:
        raise ValueError("This preregistered experiment uses 200 ms causal windows/steps")
    try:
        arrays = loadmat(mat, variable_names=sorted(KEEP))
    finally:
        mat.close()
    emg = arrays["emg"]
    if emg.ndim != 2 or emg.shape[1] not in (14,16) or not np.all(np.isfinite(emg)):
        raise ValueError("Malformed EMG array")
    if any(arrays[key].size != len(emg) for key in ("stimulus", "restimulus")):
        raise ValueError("EMG and labels have different sample counts")
    subject, day, acquisition = (int(arrays[k].item()) for k in ("subj", "daytesting", "time"))
    tag = f"S{subject}_D{day}_T{acquisition}"
    if tag != source["session_id"]:
        raise ValueError("MAT metadata disagrees with source filename")
    signature = hashlib.sha256()
    for key in ("emg", "stimulus", "restimulus"):
        signature.update(arrays[key].tobytes(order="F"))
    raw_hash = signature.hexdigest()
    channels = np.r_[0:8,10:16] if emg.shape[1] == 16 else np.arange(14)
    old_meta = ROOT / "data" / "previous_source" / "meta" / f"{tag}.json"
    old_hash = None
    if old_meta.exists():
        old_hash = json.loads(old_meta.read_text())["sha256"]
        if old_hash != raw_hash:
            raise ValueError("Mirror EMG/labels differ from previously saved official-array digest")
    fs, block = 2000, 400
    used = len(emg)//block*block
    x = np.ascontiguousarray(emg[:used, channels], dtype=np.float32)
    features = []
    # Causal IIR filtering carries state through the entire observed session.
    # RMS uses the 400 filtered samples ending now; IIR state uses only the past.
    for band in BANDS:
        filtered = sosfilt(butter(2, band, fs=fs, btype="bandpass", output="sos").astype(np.float32), x, axis=0)
        np.square(filtered, out=filtered)
        power = filtered.reshape(-1, block, 14).mean(axis=1, dtype=np.float64)
        features.append(0.5*np.log(np.maximum(power, 1e-18)))
        del filtered, power
    X = np.concatenate(features, axis=1).astype(np.float32)
    y = map_labels(arrays["restimulus"])[block-1:used:block]
    stimulus = map_labels(arrays["stimulus"])[block-1:used:block]
    raw_y = map_labels(arrays["restimulus"])
    starts = np.flatnonzero((raw_y >= 0) & (raw_y != np.r_[-1, raw_y[:-1]]))
    raw_trial = np.full(len(raw_y), -1, dtype=np.int32)
    raw_intervals = []
    for trial, start in enumerate(starts):
        end = int(start)+1
        while end < len(raw_y) and raw_y[end] == raw_y[start]:
            end += 1
        raw_trial[start:end] = trial
        raw_intervals.append({"trial_id": trial, "label": int(raw_y[start]),
                              "raw_start": int(start), "raw_end_exclusive": end,
                              "start_seconds": float(start/fs), "end_seconds": float(end/fs)})
    trial_id = raw_trial[block-1:used:block]
    timestamps = np.arange(1, len(X)+1, dtype=np.float64) * 0.2
    if len(X) != len(y) or len(y) != len(trial_id) or not np.all(np.isfinite(X)):
        raise ValueError("Invalid extracted feature stream")
    metadata = {**source, "subject": subject, "day": day, "acquisition": acquisition,
                "step_seconds": 0.2, "raw_sample_rate_hz": fs,
                "raw_samples": int(len(emg)), "raw_shape": list(emg.shape),
                "dropped_tail_samples": int(len(emg)-used),
                "channels_zero_based": channels.tolist(), "bands_hz": list(BANDS),
                "feature_description": "causal Butterworth prototype-order-2 bandpass, 200ms trailing log-RMS, nonoverlapping 200ms step",
                "filter_butterworth_prototype_order": 2, "bandpass_transfer_order": 4,
                "filter_initial_state": "zero at each recording start; state carried continuously within recording",
                "feature_dimension": 56, "frames": len(X),
                "input_contains": "EMG features only; no labels, prompts, trial IDs, day/session/time features",
                "normalization": "none; fit a transform on training data only downstream",
                "raw_array_sha256_fortran_emg_stimulus_restimulus": raw_hash,
                "previous_official_array_sha256": old_hash,
                "matches_previous_official_arrays": old_hash == raw_hash if old_hash else None,
                "label_raw_to_output": {str(int(k)): int(v-1) for v,k in enumerate(RAW_CODES)},
                "frame_counts_by_label": {str(int(k)): int(v) for k,v in zip(*np.unique(y,return_counts=True))},
                "action_trials": len(starts), "intervals": raw_intervals,
                "recording_gap_policy": "separate recorded sessions; unobserved inter-session time is not fabricated"}
    destination.mkdir(parents=True, exist_ok=True)
    npz = destination / f"{tag}.npz"
    temp = destination / f"{tag}.tmp.npz"
    np.savez_compressed(temp, X=X, y=y, stimulus=stimulus, trial_id=trial_id,
                        timestamps=timestamps, session_id=np.array(tag), subject=np.array(subject),
                        day=np.array(day), acquisition=np.array(acquisition), step_seconds=np.array(0.2))
    os.replace(temp, npz)
    metadata["feature_file_sha256"] = hashlib.sha256(npz.read_bytes()).hexdigest()
    write_json(destination / f"{tag}.json", metadata)
    return metadata


def load_sessions(directory: str | Path | None = None, subject: int = 1) -> list[dict]:
    base = ROOT / "data" / "sessions" if directory is None else Path(directory)
    sessions = []
    for path in sorted(base.glob(f"S{subject}_D*_T*.npz")):
        if not path.with_suffix(".json").exists():
            continue  # A writer may have atomically published the NPZ just now.
        with np.load(path, allow_pickle=False) as data:
            session = {key: data[key].copy() for key in data.files}
        for key in ("subject", "day", "acquisition", "step_seconds", "session_id"):
            session[key] = session[key].item()
        session["metadata"] = json.loads(path.with_suffix(".json").read_text())
        sessions.append(session)
    return sessions


def audit_sessions(directory: str | Path | None = None, subject: int = 1) -> dict:
    """Verify saved artifacts, frame/interval alignment and actual completeness."""
    base = ROOT / "data" / "sessions" if directory is None else Path(directory)
    rows = []
    sessions = load_sessions(base, subject)
    for session in sessions:
        tag, metadata = session["session_id"], session["metadata"]
        X, y, trials = session["X"], session["y"], session["trial_id"]
        T = len(y)
        endpoint_samples = np.arange(T, dtype=np.int64)*400+399
        expected_y = np.full(T, -1, dtype=np.int8)
        expected_trials = np.full(T, -1, dtype=np.int32)
        for interval in metadata["intervals"]:
            mask = ((endpoint_samples >= interval["raw_start"]) &
                    (endpoint_samples < interval["raw_end_exclusive"]))
            expected_y[mask] = interval["label"]
            expected_trials[mask] = interval["trial_id"]
        checks = {
            "finite_float32_features": X.dtype == np.float32 and bool(np.isfinite(X).all()),
            "feature_shape": X.shape == (T, 56),
            "all_frame_arrays_aligned": all(len(session[k]) == T for k in ("stimulus", "trial_id", "timestamps")),
            "known_labels": set(np.unique(y)).issubset(set(range(-1, 7))),
            "all_rest_preserved": bool(np.array_equal(y == -1, trials == -1)),
            "labels_match_source_intervals": bool(np.array_equal(y, expected_y)),
            "trials_match_source_intervals": bool(np.array_equal(trials, expected_trials)),
            "trial_count": len(np.unique(trials[trials >= 0])) == metadata["action_trials"],
            "timestamp_grid": bool(np.allclose(session["timestamps"], np.arange(1,T+1)*0.2, atol=1e-10, rtol=0)),
            "source_sample_count": T*400 + metadata["dropped_tail_samples"] == metadata["raw_samples"],
            "feature_file_sha256": hashlib.sha256((base/f"{tag}.npz").read_bytes()).hexdigest() == metadata["feature_file_sha256"],
            "source_array_digest_matches_saved_official": metadata["matches_previous_official_arrays"] is True,
        }
        rows.append({"session_id": tag, "day": session["day"], "acquisition": session["acquisition"],
                     "frames": T, "recorded_seconds_retained": T*0.2,
                     "rest_frames": int((y == -1).sum()), "action_frames": int((y >= 0).sum()),
                     "action_trials": metadata["action_trials"], "feature_dimension": 56,
                     "frame_counts_by_label": {str(int(k)):int(v) for k,v in zip(*np.unique(y,return_counts=True))},
                     "trials_by_label": {str(k):sum(int(i["label"]==k) for i in metadata["intervals"]) for k in range(7)},
                     "feature_minimum": float(X.min()), "feature_maximum": float(X.max()),
                     "source_bytes": metadata["source_bytes"],
                     "transferred_bytes": metadata["transferred_bytes"],
                     "raw_array_sha256": metadata["raw_array_sha256_fortran_emg_stimulus_restimulus"],
                     "feature_file_sha256": metadata["feature_file_sha256"],
                     "checks": checks, "passed": all(checks.values())})
    expected = [f"S{subject}_D{day}_T{acquisition}" for day in range(1, 6) for acquisition in (1, 2)]
    available = {row["session_id"] for row in rows}
    unique_sources = len({row["raw_array_sha256"] for row in rows}) == len(rows)
    unique_features = len({row["feature_file_sha256"] for row in rows}) == len(rows)
    return {"subject": subject, "expected_sessions": expected,
            "environment": {"python": sys.version.split()[0], "numpy": np.__version__, "scipy": scipy.__version__},
            "feature_frontend": {"bands_hz": list(BANDS), "raw_sample_rate_hz": 2000,
                                 "window_samples": 400, "step_samples": 400,
                                 "filter": "causal sosfilt, Butterworth prototype order 2 per band",
                                 "filter_dtype": "float32", "power_mean_dtype": "float64",
                                 "feature_dtype": "float32", "normalization": "none"},
            "missing_sessions": [tag for tag in expected if tag not in available],
            "completed_sessions": len(rows),
            "source_array_hashes_unique": unique_sources, "feature_file_hashes_unique": unique_features,
            "all_available_passed": all(row["passed"] for row in rows) and unique_sources and unique_features,
            "total_frames": sum(row["frames"] for row in rows),
            "total_recorded_seconds_retained": sum(row["recorded_seconds_retained"] for row in rows),
            "total_rest_frames": sum(row["rest_frames"] for row in rows),
            "total_action_frames": sum(row["action_frames"] for row in rows),
            "total_action_trials": sum(row["action_trials"] for row in rows),
            "sessions": rows}


def run_one(subject: int, day: int, acquisition: int) -> dict:
    tag = f"S{subject}_D{day}_T{acquisition}"
    destination = ROOT / "data" / "sessions"
    if (destination/f"{tag}.npz").exists() and (destination/f"{tag}.json").exists():
        return json.loads((destination/f"{tag}.json").read_text())
    print(json.dumps({"event":"fetch_start","session":tag}),flush=True)
    mat, source = fetch_session(subject, day, acquisition, ROOT/"data"/"raw")
    metadata = extract_session(mat, source, destination)
    print(json.dumps({"event":"session_ready","session":tag,"frames":metadata["frames"],
                      "verified_official_hash":metadata["matches_previous_official_arrays"]}),flush=True)
    return metadata


def main() -> int:
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--subject",type=int,default=1)
    parser.add_argument("--days",type=int,nargs="+",default=[1,2,3,4,5])
    parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--audit-only",action="store_true",help="Check existing feature files without fetching")
    args=parser.parse_args()
    if not 1 <= args.subject <= 10 or any(not 1 <= day <= 5 for day in args.days) or args.jobs != 1:
        parser.error("subject 1..10, days 1..5; this bounded pipeline requires jobs=1")
    if args.audit_only:
        audit = audit_sessions(subject=args.subject)
        write_json(ROOT/"data"/"data_audit.json",audit)
        print(json.dumps({k:v for k,v in audit.items() if k != "sessions"}),flush=True)
        return int(not audit["all_available_passed"] or bool(audit["missing_sessions"]))
    errors=[]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures={pool.submit(run_one,args.subject,day,acq):(day,acq) for day in args.days for acq in (1,2)}
        for future in as_completed(futures):
            try: future.result()
            except Exception as error:
                record={"day":futures[future][0],"acquisition":futures[future][1],"error":str(error),"type":type(error).__name__}
                errors.append(record);print(json.dumps(record),flush=True)
    inventory={"subject":args.subject,"requested_days":args.days,"errors":errors,
               "available_sessions":[s["session_id"] for s in load_sessions(subject=args.subject)]}
    write_json(ROOT/"data"/"acquisition_inventory.json",inventory)
    audit = audit_sessions(subject=args.subject)
    write_json(ROOT/"data"/"data_audit.json",audit)
    return int(bool(errors) or not audit["all_available_passed"])


if __name__ == "__main__":
    raise SystemExit(main())
