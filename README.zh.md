# Kourovka 11.63 · 带挠单关系群中的自由子群

[English](README.md) · [Zenodo 预印本 · DOI 10.5281/zenodo.24855517](https://doi.org/10.5281/zenodo.24855517) · [英文论文 PDF](paper/moldavanskii-11-63.pdf) · [中文完整证明](docs/proof.zh.md)

**答案是肯定的。** 设单关系群 $G$ 含非平凡有限阶元，$N$ 为其全部有限阶元生成的子群。每个满足 $H\cap N=1$ 的子群 $H$ 都是自由群。原题对 $H$ 和 $G$ 的生成元个数均不作限制。D. I. Moldavanskiĭ 于 1990 年提出此题。[编辑方题面，第 54 页](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=54)

书面证明比较 $G=\langle X\mid r^n\rangle$ 与商群 $G/N=\langle X\mid r\rangle$ 的两个分解。限制到 $H$ 后二者都是自由分解。比较映射在二维上可被 $n$ 整除，因此对 $p\mid n$，它在模 $p$ 的二维上同调上既为零，又是同构。由此得到 $H$ 在 $\mathbf F_p$ 上的上同调维数至多为一，再由 $H$ 无挠推出自由性。[英文稿源文件](paper/moldavanskii-11-63.tex) · [核查记录](verification/review.md)

**Lean 验证范围。** 主定理 `answer` 以五组已发表的数学结果为显式前提，包括挠元定理、关系模正合列、Lyndon 恒等定理、无挠群的上同调维数判据和 Kurosh 子群定理。`answer'` 用任意秩的经典结果将前提减为四组。两条定理都保留这些参数。项目附有模块化证明、独立单文件、带版本锁的复算脚本及负对照。[原题定义](proof/Moldavanskii1163/Statement.lean) · [主定理](proof/Moldavanskii1163/Final.lean) · [前提对照](docs/HYPOTHESES.md) · [复算说明](BUILD.md)

Shuo Zhang（SRestia）组织研究并发布工作论文。Claude Fable 5.2 完成数学证明和 Lean 开发，Codex 独立复核并整理英文稿与发布包。本次公开的是项目工作论文。[文献核验](verification/literature-check.md) · [贡献记录](verification/provenance.md)

[Windows 公开克隆复算](verification/public-clone-windows.txt) · [Linux 公开克隆复算](verification/public-clone-linux.txt)
