# Plagne's Restricted Self-Sum Conjecture for All Abelian Groups

Qian Peng and Peiwei Wu

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

First released December 30, 2026. The [published preprint](https://doi.org/10.5281/zenodo.25791299)
corresponds to version 1.0.1. This source revision is prepared for 2.0.0.
The published PDF predates the general weighted comparison and the
exact two-set results.

## The self-sum bound

For every finite nonempty subset $A$ of an abelian group $G$, write
$S(A)=\{a+b : a,b\in A,\ a\ne b\}$. Theorem 1.1 gives

$$
|S(A)|\ge \mu_G(|A|)-2,\qquad
\mu_G(m)=\min_{\substack{C\subseteq G\\ |C|=m}}|C+C|.
$$

This is the self-sum form of [Plagne's Conjecture 6](https://pcwww.liv.ac.uk/`karpenk/JournalUDT/vol01/no1/PlagneII06.pdf#page=4),
recorded as [Conjecture 11 in Bajnok's preprint](https://arxiv.org/pdf/1305.2141v2#page=8).
Plagne allows two distinct sets even at equal sizes.

## Weighted sums and pairs of prescribed sizes

Theorem 1.3 determines the ordinary minimum for columns of integer
heights between zero and a common cap $p$ on a finite abelian group
of order $q$. For total mass $m>0$ the minimum is

$$
M_p(q,m)=\min_{\substack{e\mid q\\d\in\{e,pe\}}}
d(2\lceil m/d\rceil-1).
$$

The period of the sum acts either on the indices alone or on whole
columns. For $p=1$ or $p\ge3$, charging two levels for a repeated
index leaves at least $M_p(q,m)-2$ levels. The restricted profile
keeps the largest individual contribution in each column.
The ordinary minimum can be strictly larger than $\mu_{C_{pq}}(m)$
when $p$ is composite.

Theorems 8.1 and 9.1 determine the minimum number of sums
$x+y$ with $x\in X$, $y\in Y$, $x\ne y$ in a finite abelian group
of order $n$, for every pair of positive sizes $r,s$ with $r+s\ge n$.
Put $t=|G[2]|$.

- Above the threshold at most two sums are missing. For excess
  $c=r+s-n>t$ every sum occurs. Otherwise two can be omitted precisely
  when some odd divisor $d>1$ of $n$ satisfies
  $\min(r,s)\ge c(d+1)/2$ and either $c<t$ or $d\mid(2r-c)$.
  In the remaining cases the minimum is $n-1$.
- At equality put $D=\gcd(r,s)$. The minimum is $n-D$ if $D\nmid t$.
  If $D\mid t$, it is $n-D-1$ with one exception. It is $n-D-2$
  when $t\ge4D$ and $\min(r,s)\ge D(d+2)$ for some odd prime $d\mid n$.

The paper does not settle the general two-set conjecture below this
threshold. The special case $X=Y$ is covered by Theorem 1.1 at every size.

## Earlier work and dependencies

Two earlier results together imply the finite self-sum bound.
[Wang's Theorem 1.1 and Proposition 6.1](https://arxiv.org/abs/2612.06900v1)
supply the odd-order hypothesis in the index-two reduction of
[`wispiANt/lean-proofs`, commit `5f9c7bc`](https://github.com/wispiANt/lean-proofs/tree/5f9c7bc8479709ed4c59eff3b927f535d788c057/plagne-restricted-doubling).
The general Lean statement in that repository assumes the odd-order
inequality. Its result for groups with cyclic odd part is unconditional.
[Guo](https://doi.org/10.1016/j.disc.2009.06.028) classified the
two-omission case at $r+s=n+t$.

The proof here uses Kneser's addition theorem and the structure theorem
for finitely generated abelian groups. The prime-order estimate is
proved by interpolation. Only the supplementary cap-two deduction
in Proposition 6.3 assumes Wang's odd-order inequality. The self-sum,
weighted and dense-pair theorems are independent of this input.
The repository contains an analytic proof and finite checks in Python.

## Examples

| Group | Set | Restricted size | Ordinary size | Ordinary minimum |
| --- | --- | ---: | ---: | ---: |
| $\mathbb{Z}/7\mathbb{Z}$ | $\{0,1,2\}$ | 3 | 5 | 5 |
| $\mathbb{Z}/7\mathbb{Z}$ | $\{0,1,3\}$ | 3 | 6 | 5 |
| $\mathbb{Z}/444\mathbb{Z}$ | Romman's 19-element set | 34 | 36 | 36 |

The last row illustrates equality in Plagne's bound.
[Ali Romman](https://doi.org/10.5281/zenodo.25175368) (November 28, 2026)
lifted [Bajnok's seven residues modulo 12](https://arxiv.org/abs/1305.2141v2)
to give 34 restricted sums at $(n,m)=(444,19)$, disproving the stronger
cyclic prediction of 35. Romman left the exact minimum open.
The [cyclic result by `wispiANt`, commit `a6315f7`](https://github.com/wispiANt/lean-proofs/tree/a6315f764567a0e1cc0e71adca265a02a86d4930/cyclic-restricted-doubling)
(December 17, 2026) gives the exact minimum of 34.

## Reproducing the finite checks

From the directory containing `verify.py`, run Python 3.9 or later
with assertions enabled. The program uses only the standard library.

```sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

A successful run prints a JSON summary, exits with status zero, and
writes nothing to standard error. The checks include

- all 37,883 nonempty subsets across the abelian group types of orders
  1 through 14, with direct minimization at each size,
- reconstruction of restricted sums with carries for all 13,308
  nonempty subsets at orders 2 through 12, plus 1,982 binary systems,
- 167,347 odd-order weight profiles and 1,055,391 ordered pairs of
  nonempty sets with the larger size first in the index-two check,
- 446,386 profiles across 55 choices of group and cap, including
  composite caps, and 83,354 pairs of column sets for the mixed estimate,
- 367,195 unordered pairs above the threshold and 162,925 at equality
  through order 10, including direct minimization for each pair of
  sizes and tests of families with common omissions,
- explicit extremal pairs at the boundary for 4,056 group and size
  choices through order 64, and 32 unequal-size examples at excess one,
- the examples above, the prime interpolation coefficient, and two
  examples of reduction from a group with torsion and free coordinates.

For wider finite searches, including auxiliary inequalities, run

```sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py --extended
```

The checks search for counterexamples on the stated finite domains.
The counts overlap. The general proof uses no computation, and the
supplementary tests of stronger inequalities assert no general results.

## Citation and integrity

The preferred citation in `CITATION.cff` describes the preprint.
The [repository](https://github.com/zxcipo753/plagne-restricted-self-sum-abelian-groups)
is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

This source package contains `main.tex`, `verify.py`, `README.md`,
`CITATION.cff` and `.zenodo.json`. The integrity manifest covers all
five files. Run the following command in this directory to verify it.

```sh
shasum -a 256 -c SHA256SUMS.txt
```
