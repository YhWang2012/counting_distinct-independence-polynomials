# 图的独立集多项式有多少种？

Yinghe Wang · Lean 4.36.0 · [English](README.md)

记 $D(n)$ 为所有 $n$ 个顶点的简单图所能产生的不同独立集多项式的数量。多项式的 $k$ 次项系数记录大小为 $k$ 的独立集个数，常数项计入空集。

[MainResult.lean](MainResult.lean) 中的 `IP.log_D_theta` 证明了 $\log D(n)=\Theta(n^2)$。定理 `IP.finite_bounds` 给出了对每个 $n\ge 0$ 成立的有限上下界。

$$
2^{\lfloor(n+3)/4\rfloor\lfloor(n+3)/6\rfloor} \le D(n) \le 2^{\binom{n}{2}}.
$$

本工程对应论文《图的独立集多项式有多少种？》的定理 1，研究动机来自 [Kovács 和 Nagy 的问题 8.2](https://arxiv.org/pdf/2505.24794v2#page=17)。定理 2 和定理 3 中更精细的常数界尚未形式化。

## 编译与核验

安装 [Elan](https://github.com/leanprover/elan) 后，在 [lakefile.toml](lakefile.toml) 所在目录执行以下命令。首次运行需要联网获取指定的工具链、依赖及 Mathlib 缓存。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) 会打印定义、定理陈述与公理依赖。主定理 `IP.log_D_theta` 的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。

还可以用 Lean 内核在各模块的导入环境中重新检查全部八个模块的声明。

```sh
lake env leanchecker -v Basic Clique Blocks Counting Decode Encoding Growth MainResult
```

内存有限时，可按[核验日志](verification.log)中的命令逐个模块运行。日志包含干净构建结果、公理审计、文件哈希、内核复核结果及依赖版本。[lean-toolchain](lean-toolchain) 和 [lake-manifest.json](lake-manifest.json) 锁定了工具链和依赖版本。

## 证明导读

当 $a,c$ 为正整数时，用两个团之间缺失的边编码一个 $a\times c$ 二进制矩阵。扣除行号较大的各行的贡献后，读取一个系数就能恢复当前行。因此，只要 $2a+3c\le n+3$，就有 $D(n)\ge 2^{ac}$。

| 文件 | 作用 |
| --- | --- |
| [Basic.lean](Basic.lean) | 从 Mathlib 的独立集定义出发，定义独立集多项式 |
| [Clique.lean](Clique.lean) | 对添加一个团后的独立集分类计数 |
| [Blocks.lean](Blocks.lean) | 计算不相交的团在顶点受限时的贡献 |
| [Encoding.lean](Encoding.lean) | 构造图并证明多项式恒等式 |
| [Decode.lean](Decode.lean) | 证明可以唯一恢复矩阵 |
| [Counting.lean](Counting.lean) | 定义 $D(n)$，证明重新标号不改变多项式并给出图数上界 |
| [Growth.lean](Growth.lean) | 从有限上下界推出对数的二次增长阶 |
| [MainResult.lean](MainResult.lean) | 汇总构造与计数论证，证明主定理 |

OpenAI 的语言模型在推导和检验论证、编写 Lean 证明方面提供了实质性帮助。
