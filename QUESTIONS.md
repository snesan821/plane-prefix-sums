# Questions and decisions

Sri Nesan · 27 December 2026

The same formula appears in [Lawrence Hollom, 2 November 2026, Question 4.3, p. 27](https://arxiv.org/pdf/2611.03427v1#page=27) and [11 December 2026, Question 3.3, p. 17](https://arxiv.org/pdf/2611.03427v2#page=17). The first asks for the value, the second for asymptotic growth. Both ask first about the least dimension forcing a given threshold. All results here preserve the original order.

| Question | Verdict | Reason or result |
|---|---|---|
| Exact $H(1)$ and $H(2)$ | Settled | $H(1)=1$ and $H(2)=h=1.6835119214\ldots$. Theorem 1 and [Plane.sharp](lean/Printed.lean) give the formula and strict endpoint. |
| Does the planar result require shorter vectors? | Settled | The same supremum holds with only unit vectors. Lemma 3 gives a word of length $2n+2$ with deficit at most $2/(2^n\sqrt{4+t^2})$. |
| Least dimension forcing a prefix of magnitude at least $A$ | Settled for $0<A\le752/\sqrt{172548}$ | One through $1$, two on $(1,h)$, three from $h$ through the endpoint. Larger thresholds are undetermined here. |
| Exact unrestricted $H(3)$ | Tried | A 21-column word gives $752/\sqrt{172548}$ and three generators give $\sqrt6$ as an upper bound. The planar merge fails on three orthogonal unit axes. |
| Growth of unrestricted $H(d)$ | Tried | Theorem 7 doubles Kintali's stated guarantee on the indicated subsequence and interpolates to every dimension. The factor two comes from the alternating scalar word in Victor Reis's 2023 thesis (Claim 139, p. 121), which Cookson and Shah (p. 5) had already combined with Kintali's nesting for another norm. The tree argument cannot give more than $\sqrt s$ for $s$ scalar leaves. It leaves the growth order unresolved. |
| Dense sign columns in dimensions one through six | Settled | Integer radii $1,2,2,3,4,4$ before dividing by $\sqrt d$. Theorem 8 is a computer-assisted proof for all lengths. |
| Common permutation allowed | Dropped | [Shiva Kintali, 4 December 2026, Theorem 1, p. 2](https://shivakintali.github.io/papers/FreelyReorderedKomlos.pdf#page=2) gives a dimension-free bound. See also [Hollom v2, p. 16](https://arxiv.org/pdf/2611.03427v2#page=16). The permutation changes the problem. |
| Signs replaced by arbitrary real coefficients of magnitude at least one | Dropped | [Kintali, 15 September 2026, Theorem 3.1, p. 5](https://shivakintali.github.io/papers/StrongKomlos.pdf#page=5) covers this stronger model. In the scalar word one can multiply each short step of size $a$ by $-1/a$ after a positive unit step. The drift disappears and the resulting walk can be centered at radius $1/2$. |

For the proofs, counterchecks and exact finite data see [PROOFS.md](PROOFS.md). The scope of the literature search is in [AUDIT.md](AUDIT.md).
