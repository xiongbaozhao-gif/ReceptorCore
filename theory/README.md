# 受体核心的联合学习

**[中文正稿](RC-joint-learning.pdf)** · **[English paper](RC-joint-learning-EN.pdf)** · [返回 RC 理论首页](../README.md)

给定正确答案，哪些内部状态轨迹能产生这个答案？多段经验能否共用一组连接权重？如果不能，怎样判断哪些连接需要调整？正文第 2 章定义状态和发放规则，第 3 章依次讨论目标轨迹搜索、多拍联合反解与结构修改，第 4 章给出成立条件，第 5 章报告实验。

## 阅读顺序

| 要查的问题 | 中文起始页 | 英文起始页 | 对应材料 |
| --- | ---: | ---: | --- |
| 状态如何随输入演化，何时产生输出 | 7 | 6 | 附录 A |
| 怎样从行为要求反求轨迹和共享参数 | 19 | 15 | 附录 B、C |
| 怎样找到冲突并选择结构修改 | 30 | 24 | 附录 D |
| 在哪些条件下可以实现、泛化和持续学习 | 41 | 33 | 附录 E、F 及下方证明索引 |
| 实验如何检验这些条件 | 69 | 55 | 第 5.8 节肌电实验见中文第 76 页、英文第 60 页 |

## 定理与源码

[数学证明与补充材料（中文）](appendix.pdf) · [Mathematical Proofs and Supplementary Material (English)](appendix-EN.pdf) · [Lean 4 工程](RC_Lean4/)

中文正稿为 2026 年 12 月 31 日形式化校订版，共 81 页。英文正稿根据同一版本翻译，重新排版为 64 页。两版的章节、公式、定理和图表编号一致。原始核对记录中的 PDF 页码对应校订前的 59 页 LaTeX 正文。下表列出中英文正稿及校订前原稿的页码，每行链接到一处相关声明。完整证明可能跨越多个模块，所有对应关系见[正文定位表](RC_Lean4/正文定位.tsv)。

| 编号 | 命题 | 中文页码 | 英文页码 | 原稿页码 | Lean 声明 |
| --- | --- | ---: | ---: | ---: | --- |
| 定理 4.1 | 固定目标轨迹的精确实现 | 42 | 33 | 32 | [`exact_trajectory`](RC_Lean4/Real/Trajectory.lean#L115) |
| 定理 4.2 | 目标自主搜索的局部可行性判据 | 45 | 35 | 34 | [`equation_4_1`](RC_Lean4/Real/Separation.lean#L189) |
| 定理 4.3 | 最小范数联合修正的局部二次残差收敛 | 46 | 36 | 35 | [`minimum_iteration`](RC_Lean4/Real/Convergence.lean#L295) |
| 定理 4.4 | 线性不可行证书 | 48 | 37 | 36 | [`equation_4_2`](RC_Lean4/Real/FarkasFull.lean#L204) |
| 定理 4.5 | 必要结构修复割 | 48 | 38 | 36 | [`repair_cut`](RC_Lean4/Real/Certificate.lean#L52) |
| 定理 4.6 | 最少行为状态数 | 50 | 39 | 37 | [`quotient_minimal`](RC_Lean4/RC/Generalization.lean#L112) |
| 定理 4.7 | 有限状态计算的统一实现 | 51 | 40 | 38 | [`theorem_4_7`](RC_Lean4/Real/BatchPhysical.lean#L128) |
| 推论 4.1 | 有限相容经验的精确实现 | 53 | 41 | 39 | [`corollary_4_1`](RC_Lean4/Real/BatchPhysical.lean#L190) |
| 定理 4.8 | 通用计算表达能力 | 53 | 42 | 40 | [`theorem_4_8`](RC_Lean4/Real/Universal.lean#L173) |
| 定理 4.9 | 有限经验的共享状态联合求解 | 56 | 43 | 41 | [`theorem_4_9`](RC_Lean4/Real/Capacity.lean#L108) |
| 定理 4.10 | 共享转移的精确多拍修正 | 58 | 45 | 43 | [`local_inverse`](RC_Lean4/RC/Difference.lean#L347) |
| 定理 4.11 | 有限区分长度 | 60 | 46 | 44 | [`distinguishing_bound`](RC_Lean4/RC/Generalization.lean#L228) |
| 定理 4.12 | 终答监督下的全长度泛化 | 60 | 47 | 44 | [`theorem_4_12`](RC_Lean4/Real/BatchPhysical.lean#L279) |
| 定理 4.13 | 有限共享模型族的泛化风险界 | 61 | 48 | 45 | [`theorem_4_13`](RC_Lean4/Real/Prior.lean#L45) |
| 定理 4.14 | 有序终答反馈下的持续学习 | 63 | 49 | 46 | [`no_forgetting`](RC_Lean4/RC/Deployment.lean#L63) |
| 定理 4.15 | 连续近似实现及行为误差控制 | 67 | 52 | 48 | [`theorem_4_15`](RC_Lean4/Real/ErrorBounds.lean#L89) |

## 如何核对证明

[正文核对表](RC_Lean4/正文核对表.md)说明各项命题的前提和覆盖范围。[离线审查表](coverage.html)可下载后用浏览器打开，按条目对照原文、形式命题与证明。复核环境和运行命令见[工程说明](RC_Lean4/README.md)。

原始 Lean 4.19.0 记录分为[主工程的 723 条声明](RC_Lean4/transcripts/full/PASS.txt)和[实验指标的 11 条声明](RC_Lean4/transcripts/metrics/PASS.txt)。本次发布比对了源码、校验清单与已有内核记录，未重新执行 Lean 或训练实验。

形式证明的结论受各自的假设限制。例如，定理 4.8 的构造需要精确有理运算并允许表示长度增长，定理 4.14 要求共同入口与完整有序反馈。内核检查针对形式命题，实验数据、一般结构搜索的全局完备性和多项式时间保证均不在其范围内。

## 版本说明

- 正文沿用校订稿的章节和公式编号。公开 PDF 将定理 4.15 证明中的一组不等式排为一行，保留各步推导。
- 数学附录是正文所引的 2026 年 12 月 29 日独立版本，含附录 A–F 和补充材料 S1–S2。中文版共 59 页，英文译本共 69 页，公式与定理编号一致。涉及后续修订的表述以校订稿及对应形式命题为准。
- 中英文正稿各自链接到同语言的数学附录，附录中的返回链接指向相应的正稿首页。未随文公开的研究档案保留题名，已移除私人资料库链接。中文附录所附原始内容凭据仅对应原文件。
- [2026 年 12 月 29 日历史稿](archive/RC循环动力系统学习理论_科学问题导向重构版.pdf)已归档。引用本研究时请使用本页顶部的 12 月 31 日正稿。
