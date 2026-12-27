# Running sums of plane vectors

Sri Nesan · 27 December 2026

Take any finite list of arrows in the unit disk. You can reverse some arrows, then walk them in the given order, starting at zero. **Both coordinates can stay strictly below 1.683512 in absolute value throughout.** There is a list of just 42 unit arrows for which every choice reaches more than 1.683511 in some coordinate.

[Read the nine-page paper](paper.pdf) · [TeX with both diagrams](paper.tex) · [Formal statement](lean/Printed.lean) · [Proof guide and audit](AUDIT.md) · [Detailed proofs and attacks](PROOFS.md)

## How close can we get?

Let $H(d)$ be the worst, over all finite ordered lists in the Euclidean unit ball in $d$ dimensions, of the best achievable maximum absolute coordinate over all prefixes. We choose one sign for each vector after seeing the whole list.

For the unique $t>2$ satisfying $t^3-2t^2-2=0$,

$$H(2)=h=\frac{t}{\sqrt{1+t^2}}+\frac{t}{\sqrt{4+t^2}}=1.6835119214\ldots .$$

No finite list attains $h$. Allowing only vectors of length exactly one gives the same supremum.

* [Figure 1, page 2](paper.pdf#page=2) shows why four possible endpoints suffice. Each retains a legal path back to the start. Pick one path at the end.
* [Figure 2, page 3](paper.pdf#page=3) shows how a pair of arrows can force the walk to move right. For each $n\ge0$, a list of $2n+2$ unit arrows forces a coordinate of magnitude at least $h-2^{1-n}/\sqrt{4+t^2}$. Take $n=20$ for the 42-arrow example.

## Which question does this answer?

[Lawrence Hollom, 2 November 2026, Question 4.3, p. 27](https://arxiv.org/pdf/2611.03427v1#page=27) asks for the value. [The 11 December revision, Question 3.3, p. 17](https://arxiv.org/pdf/2611.03427v2#page=17) asks for asymptotic behaviour. Both begin by asking for the least dimension that can force a threshold. [Page 9](paper.pdf#page=9) compares the printed quantifiers with the formal statement.

* In three dimensions $752/\sqrt{172548}\le H(3)\le\sqrt6$. The lower bound exceeds 1.81. The least dimension that forces $h$ itself is **three**.
* In every dimension let $s=1+\lfloor\log_2 d\rfloor$ and let $m$ be the largest power of two at most $s$. Then

$$H(d)\ge\frac{m+(\sqrt2-1)(s-m)}{\sqrt m}.$$

At $d=2^{2^k-1}$ this doubles the explicit guarantee for signs in [Shiva Kintali, 15 September 2026, Theorem 3.1, p. 5](https://shivakintali.github.io/papers/StrongKomlos.pdf#page=5). The factor two comes from starting with the alternating weights in [Victor Reis's 2023 thesis, Claim 139, p. 121](https://digital.lib.washington.edu/bitstreams/a92e53bd-06e4-4b1d-9221-51ba75b0aded/download). [Cookson and Shah, p. 5](https://hexagonmath.org/pdf/2612.08645v1#page=5) had already combined these with Kintali's nesting, for a different norm. Kintali's range bound also covers real coefficients of magnitude at least one. Our construction requires signs.

For the separate alphabet $\{-1,1\}^d/\sqrt d$, the exact values over **all finite lengths** are as follows.

| Dimension | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| Integer radius before division by $\sqrt d$ | 1 | 2 | 2 | 3 | 4 | 4 |

The exact unrestricted value in dimension three and the general growth rate remain open here. See [the question log](QUESTIONS.md).

## Check it yourself

**Finite checks.** Run the following in this folder with Python 3.9 or later. Only the standard library is used.

```sh
python3 verify.py
python3 sign_plane.py
```

The first checks the printed certificate tables, all 604 state transitions, the integer obstructions in three dimensions, the parameter intervals and small product constructions. It took about three seconds here. The second tests a signing algorithm with exact comparisons for rational data. For example, in Python use

```python
from fractions import Fraction as F
from sign_plane import signing

word = [(F(3, 5), F(4, 5)), (F(3, 5), -F(4, 5)), (0, 1)]
print(signing(word))
```

**Formal proof.** Read [Printed.lean](lean/Printed.lean), then [UnitDrift.lean](lean/UnitDrift.lean), [Three.lean](lean/Three.lean) and [Interpolate.lean](lean/Interpolate.lean). Use the toolchain and dependency revisions pinned in [lean](lean/). With a matching precompiled Mathlib and its dependencies, run

```sh
cd lean
./check.sh
```

The script looks in `.lake/packages`. For another prebuilt installation set `PACKAGES` to the absolute path of its packages directory. Set `LEAN_BIN` to the directory containing the pinned `lean` and `leanchecker` executables if necessary. The script checks one file at a time, then replays all 19 modules. It never fetches or rebuilds dependencies. See [AUDIT.md](AUDIT.md) for scope, expected output and build details.

**Article.** From the repository root run `tectonic -X compile paper.tex`. Both figures are drawn in the source.

## Credit and review

OpenAI's GPT-6.3 Astra found and wrote the proofs. Anthropic's Claude Opus 5.6 read the paper as a second AI reader, redid the steps that are proved only by hand and recomputed the tables with its own code. Sri Nesan ran the project and takes responsibility. No mathematician has refereed this work. [The audit](AUDIT.md) says what was checked how.

For the planar value, an AI assistant searched the public web, arXiv and the 2026 proceedings on 27 December 2026 and found no earlier answer. The audit records the scope of that search. Priority is uncertain.

[MIT for code and CC BY 4.0 for the article, figures and explanatory text](LICENSE).
