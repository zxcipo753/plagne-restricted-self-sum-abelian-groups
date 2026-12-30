# Plagne's Restricted Self-Sum Conjecture for All Abelian Groups

Qian Peng and Peiwei Wu

Preprint v1.0.0, December 30, 2026

## Result

For a finite nonempty set $A$ of size $m$ in an abelian group $G$, let
$S(A)=\{a+b : a,b\in A,\ a\ne b\}$. The paper proves Plagne's conjecture

$$
|S(A)|\ge \mu_G(m)-2,\qquad
\mu_G(m)=\min_{\substack{C\subseteq G\\ |C|=m}} |C+C|.
$$

The constant two is sharp. The distinction between the ordinary minimum
and the ordinary sumset of a particular set matters even for triples.

| Group | Set | Restricted size | Ordinary size | Ordinary minimum |
| --- | --- | ---: | ---: | ---: |
| $\mathbb{Z}/7\mathbb{Z}$ | $\{0,1,2\}$ | 3 | 5 | 5 |
| $\mathbb{Z}/7\mathbb{Z}$ | $\{0,1,3\}$ | 3 | 6 | 5 |
| $\mathbb{Z}/444\mathbb{Z}$ | 19-element set in the introduction | 34 | 36 | 36 |

The last example attains the bound while falling below the stronger cyclic
prediction of 35. The problem concerns sums of two distinct elements of
one set. Exact orders of additive bases are a separate question.

## Manuscript

`main.tex` contains the proof and bibliography. The proof uses Kneser's
addition theorem and the structure theorem for finitely generated abelian
groups. It derives the ordinary minimum and the prime-order estimate,
treats odd orders by counting levels of weights, and treats even orders
by splitting at index two. A finite quotient gives the general case.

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

`SHA256SUMS.txt` covers the five source and metadata files. It excludes
the manifest itself and the compiled PDF. To check it from this directory, run

```sh
shasum -a 256 -c SHA256SUMS.txt
```
