# What was checked, and how

Sri Nesan · 27 December 2026

[Paper](paper.pdf) · [Hand proofs and attacks](PROOFS.md) · [Formal statement](lean/Printed.lean) · [Question log](QUESTIONS.md)

## Evidence by claim

| Claim in the article | Evidence | Scope |
|---|---|---|
| Theorem 1, exact planar value and strict finite upper bound | [Plane.sharp](lean/Printed.lean) | Every finite ordered list of real vectors in the closed disk, one sign function for the whole list |
| Lemma 3, a list of $2n+2$ unit vectors | [Plane.unit_drift and Plane.sharp_unit](lean/UnitDrift.lean) | Unit squared norms, number of columns and a bad prefix for every signing. The second theorem uses the cubic root directly. |
| Proposition 6, lower bound in dimension three | [Three.stronger](lean/Three.lean) and [verify.py](verify.py) | Lean proves the column budget and that the recursive integer test fails to stay strictly below 752. Dividing by $\sqrt{172548}$ and interpreting the recursion are by hand. Python also finds a path below 753. |
| Proposition 6, upper bound and least dimensions | [Page 6](paper.pdf#page=6), by hand | The auxiliary set has at most three generators. The proof actually controls Euclidean output. The code tests the tetrahedron, the 21-column witness and 64 seeded walks. No Lean proof of this upper bound. |
| Theorem 7, translated lower bound in every dimension | [Amp.product_rule](lean/Amplify.lean) and [Amp.interpolate](lean/Interpolate.lean) | Includes arbitrary translations, unequal tree depths and zero padding for every positive strict target. Selection of the two integer logarithms, passage to the supremum, AM–GM and tree optimality are by hand. |
| Theorem 8, six dense sign alphabets | [Page 8](paper.pdf#page=8) and [verify.py](verify.py) | Computer-assisted induction for arbitrary finite length. No Lean proof of these tables. |
| Exact rational signing algorithm | [sign_plane.py](sign_plane.py) and its derivation in [PROOFS.md](PROOFS.md) | Regression tests only for the implementation |
| Priority and review | Search log and credit below | No human refereeing. Priority remains uncertain. |

## From the question to Lean

The printed sources are [Hollom v1, 2 November 2026, Question 4.3, p. 27](https://arxiv.org/pdf/2611.03427v1#page=27) and [v2, 11 December 2026, Question 3.3, p. 17](https://arxiv.org/pdf/2611.03427v2#page=17). Both PDF pages were opened and compared with the [version history](https://arxiv.org/abs/2611.03427). The paper's pages 1 and 9 give the printed formula, both closing questions and the threshold quantifiers.

| In printed order | [Printed.lean](lean/Printed.lean) and [Plane.lean](lean/Plane.lean) |
|---|---|
| $\sup_n\sup_{v_1,\ldots,v_n\in\mathbb R^2}$ | A radius is an upper bound for this supremum precisely when it works for all lists. `∀ vs` ranges over every length. The empty list adds only zero. `V` abbreviates a pair of reals. |
| $\|v_i\|_2\le1$ | `∀ v ∈ vs, disk v` means $v_1^2+v_2^2\le1$ for each entry. Repeated vectors remain distinct occurrences. |
| $\min_{\varepsilon\in\{-1,+1\}^n}$ | The finite minimum is at most $r$ exactly when one signing stays within $r$. `controlled` places `∃ ε : ℕ → Bool` inside the list quantifier and outside the prefix quantifier. Any finite signing extends to this function. |
| $\max_{k\le n}$ | `prefixes` includes the start, then adds the head if the current bit is true and subtracts it otherwise, using the shifted function on the tail. Prefix zero is harmless for $r\ge0$. There is no permutation. |
| $\|\sum_{i=1}^k\varepsilon_i v_i\|_\infty$ | `max \|q.1\| \|q.2\|` is tested at every point in that one list of prefixes. |
| Least closed bound | `universal r ↔ value t ≤ r` for $r\ge0$. The lower construction obstructs every smaller open bound. A closed bound $r<h$ would give the open bound $(r+h)/2$. |
| Strict endpoint | The final conjunct uses $<h$. Thus even one list forcing $\ge h$ in the plane is impossible. For every smaller positive threshold there is such a list. |

[Plane.witnessed](lean/Printed.lean) converts the recursive open-square predicate `Walk` into one actual sign function. The theorem about the supremum and the printed question about the least dimension are different at the endpoint. The interpretation of the nested suprema, the identification of finite lists with the printed sequences, and the comparison of wording are mathematical reading, outside the kernel.

## Where to look in the proof

* [Plane](lean/Plane.lean) constructs the parameters, gives a constant-step drift in the disk and proves the upper implication from the geometric hypotheses. Its induction runs over the remaining list. The forward version in the article keeps the possible preceding histories.
* [Region](lean/Region.lean) defines the two ellipses and the disk. [Tangent](lean/Tangent.lean), [DiskFold](lean/DiskFold.lean), [Mixed](lean/Mixed.lean) and [MixedFold](lean/MixedFold.lean) give the fold. In the disk case the formal proof replaces the tangent calculation by a squared residual $q(q-1)(s^2-z^2)^2$ and checks the sign before unsquaring.
* [Angles](lean/Angles.lean), [Separate](lean/Separate.lean), [Gap](lean/Gap.lean), [Single](lean/Single.lean), [Double](lean/Double.lean) and [Triple](lean/Triple.lean) handle the merge. Page 5 uses the same transverse factor $0.95$ as Lean. The longer notes give an alternative derivative estimate. [ExactPlane](lean/ExactPlane.lean) assembles the proof.
* [UnitDrift](lean/UnitDrift.lean) proves the quantitative unit-vector version separately. Its gains run from $c/2^n$ through $c/2$. The second coordinate never decreases after a completed pair.
* [Amplify](lean/Amplify.lean) puts the whole word outside the quantifiers over translations and signs. `Amp.bounded` includes both ends of every block. [Interpolate](lean/Interpolate.lean) uses $m=2^k$, $s=m+l$ and $0\le l\le m$. `Amp.pad` allows any $d\ge 2^{s-1}$.
* [Witness](lean/Witness.lean) retains the earlier 17-column test. [Three](lean/Three.lean) checks the stronger 21-column word by reduction without identifying opposite points. No numerical optimization result is trusted.

## Reproducing the checks

1. Run `python3 verify.py` in the repository root. Tested with Python 3.9 on 27 December 2026, standard library only, under three seconds. The checks stay enabled by rejecting optimized mode. The program matches all the printed states and three-dimensional survivors in the TeX source, checks the ten-column example and compares both integer words with the Lean files. It tests 12, 48 and 544 inclusions respectively. These finite certificates plus the induction prove the unrestricted-length upper bounds for the sign alphabets. The comparisons and sampled products alone would not prove the continuous theorems.
2. Run `python3 sign_plane.py` for the separate algorithm tests. The empty list, 256 four-letter words, 60 seeded words of length 60 and a 522-step drift input passed. Only integers and `fractions.Fraction` are accepted. The proof of termination of the sign test is in [PROOFS.md](PROOFS.md).
3. With the pinned dependencies precompiled, run `cd lean` and `./check.sh`. The tested compiler is [Lean 4.34.1, released 24 September 2026](https://github.com/leanprover/lean4/releases/tag/v4.34.1), commit `5045d0056413266e57c625dcd7c365b10e377c52`. The local Mathlib checkout is `d13f23b723b8a846827a245b89c10fc7d3f11612`, dated 24 September 2026. See [lean-toolchain](lean/lean-toolchain) and [lake-manifest.json](lean/lake-manifest.json). The test used an existing packages directory with selective imports. A fresh dependency download and Lake build are unchecked.
4. From the root, run `tectonic -X compile paper.tex`. The resulting PDF has nine pages. Both TikZ diagrams are in the TeX file. The rendered pages were inspected, the PDF links extracted, and the integer trace and sign data independently compared with text extracted from the PDF.

The proof script uses a fresh output directory under `lean/.lake`, one low-priority compiler at a time, synchronous elaboration and a 4500 MB Lean memory setting. On Linux it also monitors resident memory. All 19 modules compiled and all 19 passed replay by `leanchecker` on 27 December 2026. Peak sampled resident use was below 2.2 GiB. Replay uses Lean's own kernel. It adds a check on the compiled modules and provides no independent mathematical review.

The output includes the following lines.

```text
'Plane.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Plane.sharp_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Amp.interpolate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Three.stronger' does not depend on any axioms
```

## Earlier work and priority

For the exact planar value, an AI assistant searched the public web, arXiv and the 2026 proceedings on 27 December 2026 and found no earlier answer. This is a limited search. It cannot establish priority for the planar value, the dimension-three bounds or the restricted alphabets.

* [Swanepoel, 4 March 2008, Theorem C, p. 1](https://arxiv.org/pdf/0803.0460#page=1) treats even prefixes of unit vectors in a normed plane. [Lund and Magazinov, 12 October 2016 revision](https://arxiv.org/abs/1510.04536) use the same input and output norm. Their [Theorem 1.2, p. 2](https://arxiv.org/pdf/1510.04536v2#page=2) gives $\sqrt3$ for Euclidean output. Their trapping-family construction and linear dependence argument are on [pp. 3–5](https://arxiv.org/pdf/1510.04536v2#page=3), and their lower construction is on [p. 6](https://arxiv.org/pdf/1510.04536v2#page=6).
* Kintali, [15 September 2026, Definition 2.1, p. 2](https://shivakintali.github.io/papers/StrongKomlos.pdf#page=2), includes arbitrary starting points. See [Lemma 2.2, p. 3](https://shivakintali.github.io/papers/StrongKomlos.pdf#page=3) for nesting, and [Theorem 3.1, p. 5](https://shivakintali.github.io/papers/StrongKomlos.pdf#page=5) for the exact earlier coefficient. Our page 7 quotes the lemma and equation (3.1). The comparison doubles the displayed lower guarantee for signs in dimensions $2^{2^k-1}$. The factor two is the gain from Reis's scalar word, whose level tends to one, over a single step, whose level is one half. The comparison makes no assertion about the true optimum of Kintali's specific matrices.
* Kintali, [4 December 2026, pp. 1–2](https://shivakintali.github.io/papers/FreelyReorderedKomlos.pdf#page=2), allows a permutation. Page 9 quotes part of Theorem 1. The typeset exponent in the bound is $10^9$. The author's PDF was opened directly and the formula checked visually.
* Cookson and Shah, [Hexagon version 1, 26 December 2026](https://hexagonmath.org/2612.08645v1), report first public circulation on 15 December. Their [Theorem 1 on p. 1 and Lemma 1 on p. 4](https://hexagonmath.org/pdf/2612.08645v1#page=4) use an $\ell_1$ constraint and two inputs in a related nesting argument. The proof of Theorem 1 on p. 5 already starts from the alternating scalar word $1,1-\gamma$ and credits it to Reis. We find it in [Victor Reis's 2023 thesis, Claim 139, p. 121](https://digital.lib.washington.edu/bitstreams/a92e53bd-06e4-4b1d-9221-51ba75b0aded/download). They state that at sparsity $s$ this improves Kintali's normalized $\sqrt s/2$ to $(1-\eta)s$. That is a bound by sparsity, not by dimension. Pages 6–7 use binary trees with $q$ leaves in dimension $2^{q-1}$. So the scalar word, two-source nesting and tree dimension count on our page 7 are not new. We found the two-source Euclidean $1/\sqrt2$ rule and the interpolated bound in dimension $d$ in neither source. The manuscript cites this overlap. The identifier is a Hexagon identifier.
* Hollom [v2, 11 December 2026, p. 17](https://arxiv.org/pdf/2611.03427v2#page=17) reports bounds of orders $\sqrt{\log d}$ and $\sqrt d$. Page 7 improves a constant on the lower side. The growth order is unresolved in this paper.

**Search scope.** Ordinary web searches included the public paper titles, the authors, “prefix discrepancy”, “fixed-order strong Komlós”, “sign-sequence constant”, “partial sums”, “vector balancing” and “Euclidean Steinitz”, including a last-week pass. Extended full-text literature searches used the public phrases for sign-sequence constants, trapping families, signed series and the prefix Komlós problem. The arXiv records and original pages above were opened. The conference checks covered the proceedings indexes for [SODA, 11–14 January 2026](https://dblp.org/db/conf/soda/soda2026.html), [SoCG, 2–5 June 2026](https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-367), [STOC, 22–26 June 2026](https://dblp.org/db/conf/stoc/stoc2026.html) and the [FOCS accepted-paper list, 8–11 November 2026](https://focs.computer.org/2026/accepted-papers/). The index searches used “Komlós”, “vector balancing”, “sign-sequence” and “discrepancy”. Coverage of unindexed papers and other venues is unchecked. No unpublished formula, numerical result, manuscript or proof was submitted as a query.

## Credit and limits of review

OpenAI's GPT-6.3 Astra found and wrote the proofs. Anthropic's Claude Opus 5.6 read the finished paper on 27 December 2026 as a second AI reader. It compared the statements with the formal ones, redid by hand the three-dimensional upper bound, the step to every dimension and the least-dimension claim, and recomputed with its own code the sign tables, the 21-step table and the 42 unit vectors. It found one wrong reason on page 5, now repaired, and asked for the credit to Reis and to Cookson and Shah. Sri Nesan ran the project and takes responsibility. No mathematician has refereed it.
