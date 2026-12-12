# Distinct sums of square roots in shrinking intervals

[中文证明 PDF](Proof.pdf) · [中文 Markdown](Proof.md) · [Research note](Sharper.md) · [Sources and changes](SOURCES.md)

Let $S$ consist of all finite sums of square roots of positive integers. Repetition is allowed and equal real values count once. For positive integers $n$, write

$$
h_n=\exp(-(\log n)^2),\qquad
B(n)=\#(S\cap[n,n+h_n)),\qquad a(n)=\#(S\cap[n,n+1)).
$$

All logarithms are natural. The headline result in [Complete.lean](Complete.lean) is

$$
\lim_{n\to\infty}\frac{\log B(n)}{n^{2/3}}
=\left(\frac{81\zeta(3)}{\pi^2}\right)^{1/3}.
$$

The follow-up in [Sharper.lean](Sharper.lean) controls the loss on every positive power scale. For each fixed $\varepsilon>0$,

$$
0\le \log a(n)-\log B(n)=o(n^\varepsilon).
$$

This compares logarithms. It does not establish a relative asymptotic such as $B(n)\sim h_n a(n)$.

## Proof map

| File | Role |
|---|---|
| [Research.lean](Research.lean) | Character proof of independence, small differences, lattice rounding, divisor bases and the count comparison. |
| [Unit.lean](Unit.lean) | Adapted Open Math Agents proof of the unit-interval asymptotic. |
| [Complete.lean](Complete.lean) | Integral evaluation, comparison of counting definitions and the theorem **RootSums.main**. |
| [Sharper.lean](Sharper.lean) | **RootSums.subpowerGap** and **RootSums.transferError**. The latter takes a unit-interval error bound as a hypothesis. |

## Reproduction

Install [Elan](https://lean-lang.org/install/) and Git. The repository pins Lean and Mathlib v4.36.0. The first run needs network access and several GB of storage. From the repository root, run the following in Bash.

~~~bash
lake exe cache get
bash verify.sh
~~~

On Windows with PowerShell, use the following commands.

~~~powershell
lake exe cache get
.\Verify.ps1
~~~

The scripts compile modules in dependency order with warnings treated as errors. The axiom reports for the main results list only propext, Classical.choice and Quot.sound. The source distribution omits build artifacts. The PDF covers the main theorem. The follow-up note is separate.

## Attribution and scope

This AI-assisted research project builds on [OEIS A397045](https://oeis.org/A397045) and [the public Lean proof](https://lefttosolve.com/p/oeis-a397045) credited to Air-crypto. The unit interval was previously studied by [Le Duy Phuc](https://doi.org/10.5281/zenodo.24521851). Related approximation results include [Iyer](https://arxiv.org/abs/2404.01069) and [Korsky](https://arxiv.org/abs/2605.27233). No claim of priority or peer review is made. See [SOURCES.md](SOURCES.md) for provenance.

Released under the [Apache License 2.0](LICENSE). The upstream [NOTICE](NOTICE) is retained.
