# Plagne's Restricted Self-Sum Conjecture for All Abelian Groups

Qian Peng and Peiwei Wu

Preprint v1.0.1, December 30, 2026

## Result

For a finite nonempty set $A$ of size $m$ in an abelian group $G$, let
$S(A)=\{a+b : a,b\in A,\ a\ne b\}$. The paper proves Plagne's conjecture

$$
|S(A)|\ge \mu_G(m)-2,\qquad
\mu_G(m)=\min_{\substack{C\subseteq G\\ |C|=m}} |C+C|.
$$

The constant two is sharp. The distinction between the ordinary minimum
and the ordinary sumset of a particular set matters even for triples.

## Earlier work and our proof

Two results posted before our December 30, 2026 release (v1.0.0) already
give a route to Plagne's conjecture for all finite abelian groups.
Yu-jie Wang's theorem on restricted sums
([arXiv:2612.06900v1](https://arxiv.org/abs/2612.06900v1), December 4, 2026,
equation (1.2) and Section 6) supplies the odd-order hypothesis of the
index-two reduction in
[`wispiANt/lean-proofs`, commit `5f9c7bc`](https://github.com/wispiANt/lean-proofs/tree/5f9c7bc8479709ed4c59eff3b927f535d788c057/plagne-restricted-doubling)
(December 23, 2026). The general Lean theorem `plagne_of_wang` is
conditional on that hypothesis. Wang's bound uses the minimum positive
representation count, so it implies the bound required for each sum.

In `main.tex` we give an independent, completely self-contained proof
using only Kneser's classical addition theorem and the structure theorem
for finitely generated abelian groups. No step depends on an unrefereed
2026 preprint. In odd order we choose a subgroup of prime order and
weight each coset by the size of its intersection with $A$. Counting
the input and output levels gives a bound for every such weight profile.
In even order we also split at index two. After counting the mixed sums,
we use only restricted sums from the larger part, estimating two dense
fibres together when necessary. A finite quotient preserving the sums
of $A$ gives a direct passage to all infinite abelian groups.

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

The problem concerns sums of two distinct elements of one set. Exact
orders of additive bases are a separate question.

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

`CITATION.cff` gives the preferred article citation. `.zenodo.json`
describes the preprint. The [repository](https://github.com/zxcipo753/plagne-restricted-self-sum-abelian-groups)
is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

`SHA256SUMS.txt` covers six files, including `main.pdf`. Only the manifest
itself is excluded. To check it from this directory, run

```sh
shasum -a 256 -c SHA256SUMS.txt
```
