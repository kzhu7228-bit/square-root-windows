# A subpower bound for the cost of shrinking the interval

For $n\in\mathbb N$ let $a(n)$ count the distinct sums in $[n,n+1)$ and $B(n)$ count those in $[n,n+\exp(-(\log n)^2))$. In particular the integer $n$ is always counted. All logarithms are natural.

## Unconditional comparison

For every fixed $\varepsilon>0$,

$$
\lim_{n\to\infty}\frac{\log a(n)-\log B(n)}{n^\varepsilon}=0.
$$

This is [RootSums.subpowerGap](Sharper.lean). It does not assume an asymptotic for either count. It bounds the logarithm of the ratio, not the ratio itself.

**Proof.** Keep the original reserve from the construction in [the proof, pp. 5–7](Proof.pdf). Choose $d=2^r$ between $4(\log n)^2$ and $8(\log n)^2$ and write

$$
L=(2^r\,2^{r^2})^3.
$$

Since $r=O(\log\log n)$, we have $L\le n^q$ eventually for each fixed $q>0$. This estimate is sharper than the earlier bound $L\le\sqrt{n}$ when $q<1/2$. Let $F(X)$ denote the cumulative count up to and including $X$. The injection used in the main proof gives $B(n)\ge F(n-L)/(n+2)^d$ for sufficiently large $n$. Also $a(n)\le F(n+1)$. Removing one nonzero summand, with a placeholder for the empty sum, gives $F(j+1)\le F(j)(j+2)^2$. Thus

$$
0\le\log a(n)-\log B(n)\le (2L+2+d)\log(n+2)
\le 8n^q\log n+16(\log n)^3.
$$

Taking $q=\varepsilon/2$ and dividing by $n^\varepsilon$ proves the assertion.

## Consequence using an external estimate

[Le Duy Phuc, Theorem 1](https://doi.org/10.5281/zenodo.24521851) gives $\log a(n)=Cn^{2/3}+O(n^{1/3})$ with $C=(81\zeta(3)/\pi^2)^{1/3}$. Applying the comparison at $\varepsilon=1/3$ gives

$$
\log B(n)=Cn^{2/3}+O(n^{1/3}).
$$

The general implication is verified in **RootSums.transferError**. For any real-valued main term $f(n)$, an eventual bound $K n^\varepsilon$ on the absolute unit-window error yields an eventual bound $(K+1)n^\varepsilon$ on the absolute short-window error. Le's specific input estimate is from a preprint and has not been formalized here. The leading limit **RootSums.main** is verified independently of that input.

## 中文摘要

记单位区间和极短区间的不同值计数分别为 a(n) 和 B(n)。保留原构造中实际使用的预留量 L，可知对每个固定的正数 q，最终 L 不超过 n 的 q 次方。结合原证明的单射与逐步计数上界，对数计数差至多为上面给出的两项之和。取 q 为 ε 的一半，即得对数差除以 n 的 ε 次方后趋于零。

这一比较定理已经由 Lean 无条件验证。结合 Le 的单位区间误差界，短区间也继承三分之一次幂的误差阶。Lean 已验证传递步骤，尚未独立验证该预印本提供的误差前提。
