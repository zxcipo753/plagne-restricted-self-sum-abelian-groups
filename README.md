# Plagne's Restricted Self-Sum Conjecture for All Abelian Groups

**Qian Peng and Peiwei Wu** · [Concept DOI 10.5281/zenodo.25789762](https://doi.org/10.5281/zenodo.25789762)  
[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) is the sole corresponding author.

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Verification script](verify.py) · [Citation](CITATION.cff) · [License](LICENSE)

The first release appeared on December 30, 2026 ([v1 DOI](https://doi.org/10.5281/zenodo.25789763)). Relative to [v1.0.1](https://doi.org/10.5281/zenodo.25791299), the **v1.1.0** package prepared on January 2, 2027 includes the general weighted comparison, the exact two-set minima at and above the density threshold, and the companion Lean 4 archive. The mathematical results already appear in the [December 30 source](https://github.com/zxcipo753/plagne-restricted-self-sum-abelian-groups/blob/2f1f40f4343596aa4b1f6a554ca21a80e3f61ebf/main.tex) used for the formalization.

## Results

**Self-sums (Theorem 1.1 and Corollary 1.2).** For a finite nonempty subset $A$ of an abelian group $G$, write $S(A)=\{a+b:a,b\in A,\ a\ne b\}$ and $\mu_G(m)=\min_{|C|=m}|C+C|$. Then $|S(A)|\ge\mu_G(|A|)-2$, with the best possible constant. This is the self-sum form of [Plagne's Conjecture 6](https://cervantes.erdospublish.org/archive/2006/udt.2006.1.issue-1/UDT.2006.1.00007/PlagneII06.pdf#page=4), recorded as [Bajnok's Conjecture 11](https://arxiv.org/pdf/1305.2141v2#page=8). [Wang's odd-order inequality](https://arxiv.org/pdf/2612.06900v1#page=20) and [§§2–6 of `wispiANt`'s index-two argument](https://github.com/wispiANt/lean-proofs/blob/5f9c7bc8479709ed4c59eff3b927f535d788c057/plagne-restricted-doubling/informal-proof.md) already imply the finite comparison. The proof here is independent of Wang's inequality.

**Columns (Theorem 1.3).** For a profile $w$ of positive mass $m$ and integer cap $p\ge1$ on a finite abelian group of order $q$, the ordinary minimum is

$$
M_p(q,m)=\min_{e\mid q,\ d\in\{e,pe\}}d(2\lceil m/d\rceil-1).
$$

The restricted total from (1.1) satisfies $B(w)\ge M_p(q,m)-2$ for $p=1$ and $p\ge3$. A column may contain more actual restricted sums than the largest single contribution used to define $B(w)$. Proposition 6.3 treats $p=2$ under the odd-order hypothesis.

**Two independently chosen sets (Theorems 8.1 and 9.1).** For nonempty $X,Y$ of prescribed sizes $r,s$ in a finite abelian group of order $n$, we determine the minimum number of sums $x+y$ with $x\in X$, $y\in Y$ and $x\ne y$ whenever $r+s\ge n$. Above the threshold at most two sums are missing. At equality, let $D=\gcd(r,s)$ and $t=|G[2]|$. Restriction lowers the ordinary minimum $n-D$ precisely when $D\mid t$. In that case (9.1) determines whether the drop is one or two. The general two-set problem below the threshold is outside the scope of the paper.

## Lean 4 formalization

The companion [Lean 4 archive](https://github.com/zxcipo753/plagne-restricted-self-sum-abelian-groups/releases/download/v1.1.0/plagne-restricted-self-sum-v102-lean4.tar.gz) (`plagne-restricted-self-sum-v102-lean4.tar.gz`, **23,212,291 bytes**, SHA-256 `39adcd45883ba747c79d6c65ce3f0019a794e0876ceff8fefb6bf343a425daa0`) covers the twenty numbered theorems, propositions, lemmas and corollaries. Its entry point is `Plagne.lean` with Lean 4.35.0 and Mathlib. The archived checks use `leanchecker`, `leanchecker-paranoid` and `nanoda_bin`. The only foundational axioms in the export are `propext`, `Classical.choice` and `Quot.sound`.

- Lemma 6.1 exposes the smaller-order induction hypothesis `CapIH`, supplied in `Plagne/Split.lean`.
- Proposition 6.3 assumes `WangOdd`. Theorems 1.1, 1.3, 8.1 and 9.1 are unconditional.
- Remarks 3.2, 4.2, 7.1 and 8.2 remain outside the formalization. No Lean proof depends on `verify.py`.

The `v102` filename and the manuscript hash emitted by `replay.py` refer to the GitHub v1.0.2 source used for the proofs. The packaged `verification.json` and `audit.py` identify the v1.1.0 manuscript.

Unpack the archive into a `lean4/` subdirectory beside `main.tex` and `verify.py` to run its offline integrity check:

```sh
mkdir -p lean4
tar -xzf plagne-restricted-self-sum-v102-lean4.tar.gz -C lean4
(cd lean4 && shasum -a 256 -c SHA256SUMS && python3 -I -B -W error audit.py && python3 -I -B -O -W error audit.py)
```

## Finite checks

The script uses the standard library of Python 3.9 or later with assertions enabled.

```sh
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
```

The default run includes exhaustive two-set minima through group order 10 and direct checks of boundary constructions through order 64. The test for (3.6) uses the weaker bound obtained by omitting $-\eta$. Adding `--extended` widens the searches and reproduces the archive's `companion.json`.

## Files and licenses

The manuscript and `verify.py` are licensed under [CC BY 4.0](LICENSE). The separate Lean 4 archive carries its own MIT license. [SHA256SUMS.txt](SHA256SUMS.txt) covers `CITATION.cff`, `LICENSE`, `README.md`, `main.pdf`, `main.tex` and `verify.py`. The Zenodo metadata and the companion archive are outside that manifest.

## AI Disclosure

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
