# Counting distinct independence polynomials

Yinghe Wang · Lean 4.36.0 · [中文说明](README.zh-CN.md)

Let $D(n)$ be the number of distinct independence polynomials of simple graphs on $n$ vertices. The coefficient of degree $k$ counts independent sets of size $k$, including the empty set for $k=0$.

[MainResult.lean](MainResult.lean) proves $\log D(n)=\Theta(n^2)$ in `IP.log_D_theta`. The finite bounds in `IP.finite_bounds` hold for every $n\ge 0$.

$$
2^{\lfloor(n+3)/4\rfloor\lfloor(n+3)/6\rfloor} \le D(n) \le 2^{\binom{n}{2}}.
$$

This project formalizes Theorem 1 of *The number of distinct independence polynomials of graphs*, motivated by [Kovács and Nagy, Problem 8.2](https://arxiv.org/pdf/2505.24794v2#page=17). The sharper constants of Theorems 2 and 3 are outside the scope of this formalization.

## Build and audit

With [Elan](https://github.com/leanprover/elan) installed, run these commands in the directory containing [lakefile.toml](lakefile.toml). The first run needs network access for the pinned toolchain, dependencies and Mathlib cache.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the definitions, theorem statements and axiom dependencies. The audit for `IP.log_D_theta` lists only `propext`, `Classical.choice` and `Quot.sound`.

To replay the declarations of all eight modules in the Lean kernel against their imports, run

```sh
lake env leanchecker -v Basic Clique Blocks Counting Decode Encoding Growth MainResult
```

For lower peak memory, pass one module per invocation. The [verification log](verification.log) records the original clean build, axiom audit, file hashes, module replays and dependency revisions. [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json) pin the versions.

## Proof guide

For positive $a,c$, the graph encodes an $a\times c$ binary matrix by the missing edges between two cliques. A row is recovered from one coefficient after removing the contributions of higher rows. The resulting injection proves $D(n)\ge 2^{ac}$ whenever $2a+3c\le n+3$.

| File | Role |
| --- | --- |
| [Basic.lean](Basic.lean) | Defines the independence polynomial using Mathlib independent sets |
| [Clique.lean](Clique.lean) | Counts independent sets after adjoining a clique |
| [Blocks.lean](Blocks.lean) | Counts choices in disjoint cliques with vertex restrictions |
| [Encoding.lean](Encoding.lean) | Constructs the graph and proves the polynomial identity |
| [Decode.lean](Decode.lean) | Proves unique recovery of the matrix |
| [Counting.lean](Counting.lean) | Defines $D(n)$, proves invariance under relabelling and bounds the number of graphs |
| [Growth.lean](Growth.lean) | Derives quadratic logarithmic growth from finite bounds |
| [MainResult.lean](MainResult.lean) | Combines the construction and the counting arguments |

OpenAI language models contributed substantially to developing and checking the arguments and writing the Lean proofs.
