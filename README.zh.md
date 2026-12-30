# Kourovka 11.63 · 带挠单关系群中的自由子群

[English](README.md) · [Zenodo 预印本 · DOI 10.5281/zenodo.24855517](https://doi.org/10.5281/zenodo.24855517) · [英文论文 PDF](paper/moldavanskii-11-63.pdf) · [中文完整证明](docs/proof.zh.md)

> **项目难度 · v1　66/120 · 4-low**　沿用原评，未纳入[本轮 v2 重评](https://github.com/SRestia/ai-for-math-research/blob/main/docs/scoring-v2.md)。

**答案是肯定的。** 设单关系群 $G$ 含非平凡有限阶元，$N$ 为其全部有限阶元生成的子群。每个满足 $H\cap N=1$ 的子群 $H$ 都是自由群。原题对 $H$ 和 $G$ 的生成元个数均不作限制。D. I. Moldavanskiĭ 于 1990 年提出此题。[编辑方题面，第 54 页](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=54)

书面证明比较 $G=\langle X\mid r^n\rangle$ 与商群 $G/N=\langle X\mid r\rangle$ 的两个分解。限制到 $H$ 后二者都是自由分解。比较映射在二维上可被 $n$ 整除，因此对 $p\mid n$，它在模 $p$ 的二维上同调上既为零，又是同构。由此得到 $H$ 在 $\mathbf F_p$ 上的上同调维数至多为一，再由 $H$ 无挠推出自由性。[英文稿源文件](paper/moldavanskii-11-63.tex) · [核查记录](verification/review.md)

**Lean 验证范围。** 主定理 `answer` 以五组已发表的数学结果为显式前提，包括挠元定理、关系模正合列、Lyndon 恒等定理、无挠群的上同调维数判据和 Kurosh 子群定理。`answer'` 用任意秩的经典结果将前提减为四组。两条定理都保留这些参数。项目附有模块化证明、独立单文件、带版本锁的复算脚本及负对照。[原题定义](proof/Moldavanskii1163/Statement.lean) · [主定理](proof/Moldavanskii1163/Final.lean) · [前提对照](docs/HYPOTHESES.md) · [复算说明](BUILD.md)

Shuo Zhang（SRestia）组织研究并发布工作论文。Claude Fable 5.2 完成数学证明和 Lean 开发，Codex 独立复核并整理英文稿与发布包。本次公开的是项目工作论文。[文献核验](verification/literature-check.md) · [贡献记录](verification/provenance.md)

[Windows 公开克隆复算](verification/public-clone-windows.txt) · [Linux 公开克隆复算](verification/public-clone-linux.txt)

## 本项目中的难度评级

### v1 原始评级与分档

第三、四层仍沿用 v1。本题没有 [v2 评分卡](https://github.com/SRestia/ai-for-math-research/blob/main/catalog/scores-v2.md)。

在我们的项目中，这道题评为 **66/120，第 4-low 层**。

**评分方法。** 分数评的是题目本身的难度，按题目被解决之前的状态估计，不因后来出现的新工具（包括我们自己的方法）或我们解题的快慢而降低；属主观估计，误差约 ±10。由一个 AI 模型提出分数，另一家厂商的模型质疑并调整。尺子从 1 到 120，分六层，每层 20 分，再按三分位分为 low、medium、high；千禧年难题级在 120。大致每升一层，所需投入增加一个数量级。已解决的名题按其解决之前的难度放置。校准点：Elizalde 猜想 6.2 ≈ 52，Chen–Lin 问题 6.2 ≈ 58。

| 层 | 分数 | 大致投入 | 参照 |
| --- | --- | --- | --- |
| 1 | 1–20 | 课程习题 | — |
| 2 | 21–40 | 竞赛高手几小时到几天 | 奥数难题 |
| 3（low / medium / high） | 41–47 / 48–53 / 54–60 | 强博士生或专家几周到几个月 | 论文末尾的问题；问题栏与 Kourovka 类问题 |
| 4（low / medium / high） | 61–67 / 68–73 / 74–80 | 专家几个月到几年，或大规模计算 | R(4,5) = 25；不存在 10 阶射影平面 |
| 5（low / medium / high） | 81–87 / 88–93 / 94–100 | 开放几十年，顶尖团队突破 | 敏感度猜想；四色定理；素数间隔有界 |
| 6（low / medium / high） | 101–107 / 108–113 / 114–120 | 半个世纪到上百年的中心问题，直至千禧年难题 | Mordell 猜想；费马大定理；庞加莱猜想 |
