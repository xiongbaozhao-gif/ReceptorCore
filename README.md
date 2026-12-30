# ReceptorCore-EMG

**[受体核心：状态、参数与计算结构的联合学习](theory/RC-joint-learning.pdf)** · 2026 年 12 月 31 日形式化校订稿 · 81 页

受体核心（ReceptorCore，RC）从期望行为出发，搜索能产生该行为的内部状态轨迹，再跨多个时刻反求共享参数。若现有结构无法满足约束，可以依据冲突证书筛选连接调整或节点增生方案，再用原始动力学复核。

## 理论文稿与证明

- [阅读指南与定理索引](theory/README.md)列出 15 条定理和 1 条推论的页码，可直接跳到对应的 Lean 声明。
- [数学证明与补充材料](theory/appendix.pdf)收录附录 A–F 及补充材料 S1–S2，共 59 页。
- [Lean 4 证明工程](theory/RC_Lean4/)提供源码、复核脚本与原始内核日志。[正文核对表](theory/RC_Lean4/正文核对表.md)逐项说明假设和适用范围。
- [12 月 29 日历史稿](RC循环动力系统学习理论_科学问题导向重构版.pdf)保留《受体核心循环动力系统学习理论》的科学问题导向重构版，共 65 页。

## 肌电分类实验

肌电实验取自 2026 年 12 月 29 日的“波形与特征对照”复核包，比较 NinaPro DB6 受试者 S1 的八种输入方式，每种使用三个独立初始化。[原实验说明](EXPERIMENT_README.md)描述包含数据和历史结果的完整复核包。运行前需准备下列本地文件。

实验部分包含 17 个 Python 文件、1 个 C++ 文件、2 个 Shell 脚本和 `requirements.txt`，以及反馈配置 `feeds/*.json` 和来源审计元数据 `data/data_audit.json`。此次更新保留原训练与评估源码，未重新训练或运行完整复现实验。

本仓库不包含原始肌电波形、特征数组、训练权重、历史逐帧预测或完整复核 ZIP。保留的审计 JSON 是数据来源与一致性记录，不能替代 `data/*.npz`。克隆仓库后须先准备对应数据，再运行训练或评估。

主要入口：

| 文件 | 用途 |
| --- | --- |
| `fit.py` | 首日反馈拟合；可按原包记录重建模型 |
| `test_model.py` | 固定权重的跨天评估及五次动作顺序置换 |
| `rc.py`、`target.py`、`interaction.py` | RC 递推、目标轨迹和共享参数求解 |
| `inputs.py`、`frontend.py` | 波形与特征输入处理 |
| `emg_data.py`、`fetch.py` | 数据获取、预处理及来源一致性核对 |
| `build.sh`、`tick.cpp` | 编译本地前向计算库 |
| `verify.py`、`restore_check.py` | 完整复核包的结果核验及模型重建核验 |

## 本地运行前提

原实验环境为 Linux 或 WSL、Python 3.12、g++、NumPy 2.3.5 和 SciPy 1.17.0。以下命令在仓库根目录执行，须保持 Python 断言开启。

先从原本地“RC_EMG_波形与特征对照_复现实验与逐动作记录.zip”恢复与本次源码对应的输入：

- 普通四频带训练与评估需要 `data/S1_D1_T1.npz` 至 `data/S1_D5_T2.npz` 共十个特征与标签文件；反馈配置已包含于本仓库。
- 波形及其他依赖原电压的组还需要 `raw/*.npy`。补齐上述特征文件后，可按原实验说明运行 `fetch.py` 获取或读取已获授权的 MAT 文件，并核验后产生这些数组。
- 离线核验、历史对照和参数重建需要从原复核包恢复对应的 `reference/`、`results/`、`metrics/` 等文件。`restore_check.py` 使用已有拟合记录和对偶系数；`verify.py` 使用历史预测与响应审计数组。
- 原 `rerun.sh` 会复制 `data/`、`feeds/`、`reference/`，再执行完整流程；须先补齐相应文件。其目标目录必须尚不存在。

数据使用应遵循 [NinaPro DB6](https://ninapro.hevs.ch/instructions/DB6.html) 的原有使用条件。请自行保管本地数据、权重和运行结果。

## 最小训练与评估示例

以下示例以四频带组 `four`、种子 `3117` 为例，前提是已恢复上述十个 `data/*.npz` 文件：

```bash
python3 -m pip install -r requirements.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
bash build.sh
python3 fit.py four 3117
python3 test_model.py four 3117
```

训练会在本地 `results/four-168-3117-1/` 写入模型及拟合记录，评估随后读取该模型并写入测试结果。使用独立工作副本运行，以免覆盖已有同名实验结果。

若运行完整波形组 `raw`，还需先准备并核对原始信号：

```bash
python3 fetch.py
python3 fit.py raw 3117
python3 test_model.py raw 3117
```

`fetch.py` 依赖匹配的 `data/data_audit.json` 和十个特征文件；网络、数据来源以及本地环境仍需自行验证。本次发布仅整理并上传现有源码与文稿，不把上传完成视为训练或复现成功。
