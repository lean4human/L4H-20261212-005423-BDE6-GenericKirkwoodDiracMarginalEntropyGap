# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The generic marginal entropy gap for Kirkwood–Dirac representations

## Original statement

    Fix any integer $d\ge 2$. Let $U\in\mathrm{U}(d)$ be Haar distributed and take the first orthonormal basis to be the coordinate basis and the second to consist of the columns of $U$. Is the following strict inequality true with Haar probability one among non-mutually-unbiased Kirkwood–Dirac representations?
    
    $$
    \min_{\psi\in\mathbb C^d,\ \|\psi\|_2=1} F_U(\psi\psi^\dagger)
    <
    \min_{\rho\in E_+(U)} F_U(\rho).
    $$
    
    Here $F_U$ is the sum of the two marginal Shannon entropies, and $E_+(U)$ is the set of all Kirkwood–Dirac nonnegative density matrices, including mixed states.

## Source or original work

    Jonathan J. Thio, Stephan De Bièvre, Crispin H. W. Barnes, and David R. M. Arvidsson-Shukur. Tight Quasiprobabilistic Entropic Uncertainty Relations for Discrete Quantum Systems. 2026 arXiv preprint, first version. Appendix B, page eight, left column, the conjecture after Equation B ten referring back to Equation B six. See also the discussion on page five.

## Definitions and assumptions

    The transition matrix is unitary. The representation uses nonzero overlaps $U_{ij}\ne 0$ for all $i,j$. The bases are non-mutually unbiased when $|U_{ij}|^2\ne 1/d$ for at least one pair $i,j$.
    
    A density matrix satisfies $\rho=\rho^\dagger$, $\rho\succeq 0$, and $\operatorname{tr}\rho=1$. For $1\le i,j\le d$ the Kirkwood–Dirac coordinate is
    $$
    Q^U_{ij}(\rho)=\overline{U_{ij}}\,(\rho U)_{ij}.
    $$
    The set $E_+(U)$ consists of the density matrices with every $Q^U_{ij}(\rho)\in[0,\infty)\subset\mathbb C$. The two Born probability distributions are $p_i=\rho_{ii}$ and $q_j=(U^\dagger\rho U)_{jj}$. Write $F_U(\rho)=H(p)+H(q)$, where $H(r)=-\sum_k r_k\log r_k$ with natural logarithms and $0\log 0=0$.
    
    Probability one means that the set of eligible transition matrices where the displayed inequality fails has measure zero for normalized Haar measure on $\mathrm{U}(d)$, for each $d\ge 2$.

## Source attribution

Authors: Jonathan J. Thio, Stephan De Bièvre, Crispin H. W. Barnes, David R. M. Arvidsson-Shukur

Location: Appendix B, page eight, left column, the conjecture after Equation B ten referring back to Equation B six. See also the discussion on page five.

The four authors posed the strict marginal entropy comparison and provided numerical evidence. Langrenez and coauthors proved the almost sure convex hull description cited in the appendix. Thio and coauthors used it to obtain the equality of the constrained entropy minima.

Previous manuscript commit: `30f4b35410f215773f58c48fc654794b15ba8f50`

## 中文题面

任取整数 $d\ge 2$。令 $U\in\mathrm{U}(d)$ 服从 Haar 分布，取坐标基为第一组正交归一基，取 $U$ 的列向量为第二组正交归一基。在非互无偏的 Kirkwood–Dirac 表示中，下列严格不等式是否以 Haar 概率一成立？

$$
\min_{\psi\in\mathbb C^d,\ \|\psi\|_2=1} F_U(\psi\psi^\dagger)
<
\min_{\rho\in E_+(U)} F_U(\rho).
$$

这里 $F_U$ 是两组边缘 Shannon 熵之和，$E_+(U)$ 是所有 Kirkwood–Dirac 非负密度矩阵组成的集合，包含其中的混态。
