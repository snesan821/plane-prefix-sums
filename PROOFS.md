# Running sums of plane vectors

Sri Nesan · 27 December 2026

For a word $v_1,\ldots,v_n$ write $P_k=\sum_{i=1}^k\varepsilon_i v_i$. We use [Hollom v1, 2 November 2026, Question 4.3, p. 27](https://arxiv.org/pdf/2611.03427v1#page=27) and [v2, 11 December 2026, Question 3.3, p. 17](https://arxiv.org/pdf/2611.03427v2#page=17). Both use

$$H(d)=\sup_n\ \sup_{v_i\in\mathbb R^d,\ \|v_i\|_2\le 1}
\min_{\varepsilon\in\{-1,+1\}^n}\max_{1\le k\le n}\|P_k\|_\infty.$$

The former asks for its value and the latter for its asymptotic behaviour. [AUDIT.md](AUDIT.md) maps each quantifier to Lean. All signs may depend on the whole ordered input.

## The plane

Let t be the root between 2 and 3 of t³−2t²−2=0. Put

    (a,b) = (1,t)/√(1+t²),     (c,d) = (2,t)/√(4+t²),
    h = b+d = a+2c,             x = a+c,      z = b−d.

Then **H(2) = h = 1.6835119214…**. Every finite sequence admits a signing
strictly inside this radius. The letter d in this plane proof is a
scalar. The cubic is strictly increasing on [2,3]. Squaring the equality
(t−1)/√(1+t²) = (4−t)/√(4+t²) gives exactly the cubic after cancellation
and both sides are positive. Also bc = 2ad.

### Unit vectors and the speed of approach

For $n\ge0$ put $\delta=c/2^n$. Take $(a,b),(c,-d)$ followed by $n$ pairs indexed by $j=0,\ldots,n-1$. Pair $j$ is

$$(c-g_j,-D_j),\quad(c,-d),\qquad
g_j=2^j\delta,\qquad D_j=\sqrt{1-(c-g_j)^2}.$$

All columns are unit vectors, and $D_j\ge d$. Suppose the walk stays strictly below $h-\delta$. By global reversal sign the first vector positively. The second must be positive since subtracting it takes the second coordinate to $h$. Before pair $j$ we have $X\ge x+g_j-\delta$ and $Y\ge z$, initially with equality. A plus reaches at least $x+c-\delta=h-\delta$ in the first coordinate. A minus puts the second coordinate at least at $z+d=b$, so subtracting the next column takes it to at least $h$. The forced signs are therefore minus then plus. The gain in the first coordinate is $g_j$ and the second does not decrease. This proves the induction, since $g_{j+1}=2g_j$. At the end $X\ge x+c-\delta=h-\delta$, also when $n=0$. Thus a word of length $2n+2$ forces at least $h-c/2^n$. This proves the lower bound for unit vectors themselves. [UnitDrift.lean](lean/UnitDrift.lean) checks the length, norms and obstruction simultaneously. The original lower bound in Plane.lean uses constant small gains and the closed disk.

### Geometry for the upper bound

Use the following union K of the disk and two ellipses, and the square B.

    q = xb/(4az),    M = x²+qz²,    B = (−h,h)²,
    K = D ∪ {(X,Y) : X²+qY² ≤ M} ∪ {(X,Y) : qX²+Y² ≤ M}.

It has both coordinate symmetries and is closed under decreasing absolute
coordinates. We will use the following rational enclosures. They follow by
substituting 2.3593040859 < t < 2.3593040860 (test the cubic at the two
endpoints), bounding square roots by squaring positive endpoints, and
ordinary interval arithmetic. Decimal constants in the inequalities are exact
rationals.

    .39024 < a < .39025,   .92071 < b < .92072,
    .64663 < c < .64664,   .76280 < d < .76281,
    1.6835 < h < 1.6836,   3.87 < q < 3.88,    1.171 < M < 1.172.

Every point of K has Euclidean length ≤ √M < 1.083. A point outside D in
the horizontal ellipse, with absolute coordinates (X,Y), has Y < .245
since (q−1)Y² ≤ M−X²−Y² < .172. Hence X > .969. Call this a horizontal
point. The vertical case swaps the coordinates.

### Lemma 1 (folding)

For u,v in K, if u+v is outside B then u−v is in K.

By symmetry take first coordinates U,V ≥ 0, U+V ≥ h. They must have
the same sign before reflection since each is at most 1.083. Neither point
can be vertical. Bound the second-coordinate difference by the sum of the
absolute second coordinates.

**Both in D.** Hold s = |U−V| fixed, decreasing U and V equally until their
sum is h. For f(w)=√(1−w²), the resulting upper bound for the second
coordinate is G(s)=f((h+s)/2)+f((h−s)/2), with 0 ≤ s ≤ 2−h. We have

    G(s)² = 2−(h²+s²)/2 + √((4−h²−s²)²−4h²s²)/2.

The right side is concave in S=s². Indeed the radical is of the form
√((4+h²−S)²−16h²), whose second derivative is negative in the interior.
At s=z the two arguments of f are b and d, so G(z)=x and
G'(z)=(−b/a+d/c)/2=−b/(4a). Thus the derivative of G² with respect to
S is −q there. The tangent inequality, also valid by continuity at the
endpoints, gives G(s)²+qs² ≤ M.

**Both horizontal.** The coordinate differences are at most .114 and .490,
so the difference belongs to D.

**One horizontal, one in D.** Take U horizontal. We have
.969 < U ≤ √M and h−U ≤ V ≤ 1. Hence |U−V| ≤ 2U−h (also when V>U,
since 1−U < .031). Put

    Y = √((M−U²)/q),    W = f(h−U).

It suffices to show (2U−h)²+(Y+W)² ≤ 1. At U=x we have
2x−h=a, Y=z, W=d. The identity

    (2U−h)²+(Y+W)²
      = (2U−h)² + b(Y²/z + W²/d) − (dY−zW)²/(dz)

has a quadratic part with value 1 and derivative zero at x. Indeed its
derivative there is 4a+2b(−x/(qz)+c/d)=0. The leading coefficient is
4−b/(qz)−b/d < 4. At the given U, the ellipse point (U,Y) is outside D, since
Y dominates the actual vertical magnitude. Thus Y < .245. We have
|Y−z|=|U−x|(U+x)/(q(Y+z)) ≥ |U−x|, which also works at Y=0.
Here Y decreases and W increases with U, so Y−z and W−d have opposite
weak signs. Writing dY−zW=d(Y−z)−z(W−d) gives |dY−zW| ≥ d|U−x|. Since d/z>4 the subtracted square
pays for the entire quadratic increase. This proves the lemma.

### Lemma 2 (merging)

Given u,v in K and w in D, some two of the three have either sum or
difference in K.

A zero vector is immediate. Independent sign changes and permutations
of the three points preserve the conclusion. If all are in D, a nonzero
linear relation, divided by its largest absolute coefficient, puts one
vector in the form αv+βw with 0 ≤ β ≤ α ≤ 1 after sign changes and
relabeling. Subtract v to get a vector of length at most 1−α+β ≤ 1.

**Two outside D.** If both are horizontal, align the first coordinates
and subtract, as in Lemma 1. The vertical case is identical. Otherwise
choose the one whose long axis is the larger absolute coordinate of w,
and call that axis horizontal. Reflect coordinates to make this point
u=(X,Y) nonnegative. Write w=te, 0<t≤1, with e a unit vector and
e₁≥1/√2 ≥ |e₂| after a sign choice. In this paragraph set r=|u|₂.
Then

    2 u·e ≥ √2(X−Y) ≥ r².

For the second inequality use r² ≤ 1.172−2.87Y² and
1.4(.969−Y) ≥ 1.172−2.87Y² on [0,.245] (the minimum of the difference
is positive). Hence |u−te|₂² ≤ r²−tr²+t² ≤ 1 for r²−1 ≤ t ≤ 1.
For t ≤ r²−1 use the ellipse instead. We have

    2(Xe₁+qYe₂) ≥ 1.4(.969−3.88Y) ≥ 2.44(.172−2.87Y²) ≥ (r²−1)(e₁²+qe₂²).

The middle difference is decreasing and positive at .245. Expanding the
ellipse quadratic form gives u−te in K.

**Exactly one outside D.** Call it u and write r=|u|₂, e=u/r. After
swapping axes, Q(p)=p₁²+q p₂² satisfies Q(u)≤M. Write L for the bilinear
form of Q. For any unit g with e·g=m ≥0 we have

    L(e,g) ≥ m − (q−1)(1−m)/2 ≥ m − 3(1−m)/2,

since 4e₂g₂ ≥ −|e−g|₂². Suppose for contradiction that no pair works.
Write v,w as positive lengths times unit vectors g,j. Choose their signs
to make A=e·g, B'=e·j nonnegative, and put C=|g·j|. The plane Gram
determinant gives

    1 ≤ A²+(B')²+C²+2AB'C.                                           (1)

Since v,w are in D, their shorter sum or difference has squared length
≤1 if 2C ≥ min(|v|₂,|w|₂). Indeed for lengths s≤t it is then at most
t²+s²(1−t) ≤ t²(2−t) ≤ 1. Thus 2C < min(|v|₂,|w|₂).
For either disk vector of length t≥.2 its projection cosine on e is
strictly below r/2 ≤ .542. Otherwise its squared distance to u is at most
r²(1−t)+t² ≤ 1, using r²−1 < .2.

If one length t is below .2, call that vector v. Then C<.1 and |w|₂²>.96,
as even the shorter combination of v,w has squared length greater than
one. Hence B'<.542, so (1) forces A>.78. Then L(e,g)>.45, whereas
t Q(g) ≤ .2·4 = .8. Expanding Q(u−tg) shows it is at most Q(u), a
contradiction.

Both cosines are therefore below .542. In the orthonormal frame with
first direction e, the two unit directions have transverse components
of magnitude at least √(1−.542²), so C ≥ 1−2·.542² > .41. Those
components have opposite signs, since otherwise C>.5. Each vector has
length >.82. Equation (1) with C≤.5 and the other cosine ≤.542 gives
each cosine >.44. In this frame write v,w as

    (r/2−i, y), (r/2−j', −y'),      0<i,j'<.19,    y,y'≥0.

Indeed .542−.82·.44 < .19. From disk membership and distance >1
to u we get f(r/2+i)<y≤f(r/2−i), and likewise with j',y'.
The absolute change from f(r/2) in the first interval is at most .9i.
To check this, |f'| is increasing on [0,1), so the steepest average
slope needed is at most (f(.542)−f(.732))/.19 < .9. Thus with
E=i+j', v+w has coordinates (r−E,F) with |F| ≤ .9E. If E≥.1 then
(r−E)²+.81E² ≤ 1, by checking the endpoints .1 and .38 with r=1.084.
Otherwise put p=u−(v+w). Then |p|₂² ≤ 1.81E² and e·p=E. The bilinear
estimate gives

    L(e,p) ≥ E−1.5(|p|₂−E) > .47E.

Therefore Q(v+w) ≤ Q(u)−.94rE+4·1.81E² ≤ M. This final contradiction
proves Lemma 2.

### From the two lemmas to one signing

After every step keep u,v in K such that all four points ±u±v are
reachable by valid histories inside B. Start with u=v=0. With new disk
vector w, all eight formal sums ±u±v±w have valid histories up to their
last step. By Lemma 2 merge a pair with a chosen relative sign into p in
K, leaving the third vector s in K. If both p+s and p−s belong to B,
keep p,s. Otherwise Lemma 1 (changing the sign of s if necessary) puts
the other combination in K, hence in B. Keep that combination and zero.
This is induction on finite sets of reachable endpoints. It does not
require committing to one history before the last step. At the end
choose any retained history. The retained endpoints all lie strictly inside the square, including
when an equality triggered a fold. This proves the theorem.

### Thresholds and failure modes

In one dimension, choose the sign opposing the current sum. The next magnitude is at most the larger of the two previous magnitudes (sum and input), hence at most one. The word $(1)$ attains one. For a requested positive threshold $A$, the least dimension forcing a prefix of maximum norm at least $A$ is one through $A=1$, two for $1<A<h$, and three for $h\le A\le752/\sqrt{172548}$ by the certificate below. The strict upper bound excludes $A=h$ from dimension two.

- The four points are histories with different signs. Keeping one trajectory online can fail against unit vectors perpendicular to its running sum. Every step then increases the squared Euclidean norm by one.
- Replacing $K$ by the disk fails. The unit vectors $(b,a),(d,-c)$ sum to the boundary in the first coordinate, and their difference $(z,x)$ has norm above one. The second contact is $(x,z)+(c,-d)$ with first coordinate $h$ and difference $(a,b)$.
- If $r<h$ were a universal closed bound then $(r+h)/2$ would be a universal open bound, contradicted by a sufficiently large $n$. No single finite word witnesses equality. Prefix zero, included in Lean, changes no nonnegative optimum.
- The disk-only merging argument and the use of reachable sets follow [Lund and Magazinov, 12 October 2016, pp. 3–5](https://arxiv.org/pdf/1510.04536v2#page=3). Their input and output are measured in the same norm. The extra ellipse cases are needed for the two norms here.

### Constructing the planar signing exactly

The four-point invariant above gives an algorithm. Keep representatives p,q
of the pairs {±p}, {±q}. They may coincide. The test for such a retained
state is that both (p+q)/2 and (p−q)/2 belong to K. Generate the at most
eight possible successors, drop points outside the open square, and try
every pair with replacement. Lemmas 1 and 2 guarantee that some pair passes.
For each endpoint keep a pointer to the preceding history with a global
orientation bit and one new sign. Reading the pointers backwards gives
one consistent signing. Negating a whole previous history preserves all
previous tests. This costs a constant number of region tests per input
vector and linear storage for the histories. The cost of arithmetic depends
on bit lengths.

For rational input, sign_plane.py implements these tests without numerical
tolerances. With t as above, put

    D=(1+t²)(4−t)²,   X=2+t,   Z=t(5−2t),   Q=4(5−2t).

Then h²=9t²/D, q=X/Q, M=(QX²+XZ²)/(QD). Indeed c/a=2(t−1)/(4−t),
so x=X/√D and z=Z/√D. Both denominators are positive. For ellipse
membership one puts the larger squared coordinate under the smaller
coefficient. After clearing denominators reduce by t³=2t²+2. A
zero polynomial is detected exactly. Otherwise the residual quadratic
cannot vanish because the monic cubic has no rational root (test ±1,
±2), hence is irreducible over the rationals. Rational bisection of
the cubic interval and termwise enclosure must eventually decide the
sign. For tests run `python3 sign_plane.py`, or import `signing` with
a sequence of integer or Fraction pairs. The program was tested on
256 length-four words, 60 seeded rational unit-circle words of length
60, the empty list and a 522-step drift word. The code itself has not
been verified by Lean.

## Three dimensions

Write $H(d)$ for the supremum over finite words of Euclidean sub-unit columns of the minimum, over a single choice of signs in the given order, of the largest absolute coordinate of any running sum. We prove

$$1.81 < 752/\sqrt{172548} \le H(3) \le \sqrt 6.$$

**Lower bound.** Read the middle column below from top to bottom, dividing by $\sqrt{172548}$. The maximum sum of squares before division is 172548. The right column is the complete list of possible endpoints up to joint negation if every absolute coordinate so far is strictly below 752 in integer units.

```text
 i    input               representatives
 1    73  377 -154        (73,377,-154)
 2    73 -377 -154        (146,0,-308)
 3   311  200  160        (165,200,468) (457,200,-148)
 4   311  200  160        (146,0,-308) (476,400,628)
 5    71  378 -155        (75,-378,-153) (217,378,-463)
 6    75 -378 -153        (0,0,0) (292,0,-616)
 7   304 -244  142        (304,-244,142) (596,-244,-474)
 8   170  171  331        (134,-415,-189) (474,-73,473)
 9   170  171  331        (36,586,520) (304,-244,142)
10   164  219 -312        (140,-463,454) (468,-25,-170)
11     0  289  298        (468,-314,-468) (468,264,128)
12   284 -106  284        (184,370,-156)
13     0  253  329        (184,117,-485) (184,623,173)
14   290 -129  267        (474,-12,-218) (474,494,440)
15   278 -258  168        (196,246,-386)
16    76  179  367        (272,425,-19)
17   255 -327    0        (527,98,-19)
18  -226  348    0        (301,446,-19)
19   280 -306    0        (581,140,-19)
20  -171  378    0        (410,518,-19)
21   342 -235    0        empty
```

Start at zero, add and subtract the input at every survivor, discard any result meeting the cutoff and identify opposites. Negating all signs negates every prefix, which proves the recursion. The two choices at step 21 give $(752,283,-19)$ and $(68,753,-19)$. Thus equality is possible at 752, and no smaller bound works for this word. Squaring gives the displayed strict decimal comparison.

**Upper bound.** Use the trapping family idea of [Lund and Magazinov, 12 October 2016 revision, pp. 3–5](https://arxiv.org/pdf/1510.04536v2#page=3). Store at most three generators in the unit ball, with all their signed sums reachable by histories of Euclidean prefix norm strictly below $\sqrt6$. Begin with no generators. Adjoin the next input. Whenever a signed sum of two generators has norm at most one, replace the pair by that sum. This only restricts the available choices of signs.

If four vectors remain and no pair works, a nonzero linear dependence, normalized by its largest absolute coefficient and with signs absorbed, gives $u=\sum_{i=1}^3 a_i v_i$, where $0\le a_i\le1$. All four are nonzero, since zero could be merged. For each $i$, $1<\|u-v_i\|_2^2$ gives $2u\cdot v_i<\|u\|_2^2$. Taking the inner product with $u$ gives $\sum a_i>2$. Thus $\|u-\sum v_i\|_2\le\sum(1-a_i)<1$, so merge all four into one. This step uses dimension three.

After reduction, any signed pair $p,q$ of the remaining generators satisfies $2p\cdot q<\|p\|_2^2+\|q\|_2^2-1\le1$. For $j=2,3$ the squared norm of their sum over all $j$ terms is strictly less than $j+\binom j2\le6$. For zero or one term the bound is immediate. All retained sums now have legal histories through the new step. This proves the induction and the coordinate bound by norm comparison.

**Attack and checks.** A triple of orthogonal unit vectors has no short signed pair, so a rule that insists on two generators fails here. The four-vector argument uses the strict inequality from *no* short pair. In dimension four its coefficient estimate would only give a residual below two. Requiring one history before seeing the rest of the word would invalidate the proof. The four unit vectors obtained from $(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)$ by dividing by $\sqrt3$ require the four-way merge under this rule. Every signed pair has squared norm at least $4/3$, yet the sum of all four is zero. The routine `check_generators` tests this case and verifies the inductive inclusions on the 21-column example and 64 seeded walks. No optimality of the upper estimate is claimed.

The new word was found by retaining constraints from the first failures of the earlier 17-step word, varying real coordinates under the norm constraints, adding a forced suffix and rounding. Only the integer calculation is evidence. See [Three.lean](lean/Three.lean) and [verify.py](verify.py). The Python code retains both orientations, counts all completions of pruned branches, and also checks the relaxed cutoff 753. The earlier bound $14/\sqrt{61}$ can be reproduced the same way with [Witness.lean](lean/Witness.lean) and the list OLD in the program.
## All dimensions

For an integer s≥1 put m equal to the greatest power of two at most s.
For every d≥2^(s−1),

    H(d) ≥ [m+(√2−1)(s−m)]/√m ≥ 2√((√2−1)(2−√2)) √s.

One can take s = 1+⌊log₂ d⌋. In particular, on d=2^(2^k−1) the
bound is √(1+log₂ d), twice the explicit value in [Kintali, Sep 15
2026, Theorem 3.1, p. 5](https://shivakintali.github.io/papers/StrongKomlos.pdf#page=5).
The gain is in the multiplier. This does not narrow the gap in growth
orders. The conclusion works even if the signer is also free to choose
an arbitrary starting translation, with prefix zero included.

Call a finite word of Euclidean sub-unit vectors robust at level a if
for every translation and every signing at least one point, including
the starting point, has maximum norm ≥a. We use two facts.

1. **Scalar starting word.** These alternating weights are due to
   [Victor Reis's 2023 thesis, Claim 139, p. 121](https://digital.lib.washington.edu/bitstreams/a92e53bd-06e4-4b1d-9221-51ba75b0aded/download),
   and [Cookson and Shah, p. 5](https://hexagonmath.org/pdf/2612.08645v1#page=5),
   use them in this translated form. For 0<a<1, let δ=1−a and use N repetitions
   of 1,a with Nδ≥a. In the open interval (−a,a), any two successive
   increments must have opposite signs since 1+a>2a. Each pair then
   moves by δ in the same direction. If the unit step is positive, its
   starting point must be less than a−1=−δ and the pair ends below zero.
   But after N pairs the net increase is ≥a. Negative unit steps follow
   by reflection. Thus the robust level can approach 1. No fixed
   number of repetitions as a tends to 1 is claimed.
2. **Asymmetric form of Kintali's Lemma 2.2.** [Cookson and Shah, Lemma 1, p. 4](https://hexagonmath.org/pdf/2612.08645v1#page=4)
   also nest two different sources, under an ℓ₁ constraint. From a word A in r rows
   robust at a and a word B in t rows robust at b one can make a word
   in 2rt rows robust at (a+b)/√2. Label rows (j,i,±), with j in [t]
   and i in [r]. Let H and Z at each (j,i) be the sum and difference,
   respectively, of the two physical coordinates, divided by √2. This
   is an orthogonal change of coordinates. A step of the first kind
   adds an A-column to H at one j. A step of the second kind chooses
   f:[t]→[r] and adds a B-column to the t coordinates Z(j,f(j)).
   Unmentioned components are unchanged. The physical column norm in
   each case equals the source column norm.

   Make a word W_{t+1} by concatenating the second kind of embedding
   of the entire B word for every f in any fixed order. For j=t down
   to 1 make W_j by placing one copy of W_{j+1} before, between and
   after the first-kind A steps for j. Use W_1. All copies have
   independently selectable signs, and the word precedes the signing.

   In W_1, the H values of group 1 at the starts of the child copies
   trace precisely a translated signed A walk. Hence some i gives a
   magnitude ≥a at one such start, remaining frozen throughout that
   child. Descend through this child and repeat. At the resulting
   copy of W_{t+1} each j has a selected f(j) with |H(j,f(j))|≥a.
   The detector for that f occurs there. Its selected Z's follow a
   translated signed B walk, so at one of its times one such |Z|≥b.
   The larger physical magnitude there is (|H|+|Z|)/√2. This proves
   the rule, including the possibility of a witness at a block boundary.

Take m leaves of a complete binary tree, splitting s−m of the leaves
once more. At all s resulting leaves use fact 1 with the same a, and
at each internal node apply fact 2 to its children. There are s−1
internal vertices, so the dimension is 2^(s−1). Each split leaf now
contributes √2 a in place of a before the common factor 1/√m.
Pad extra rows with zeros. Set the offset to zero and let a tend to 1.
The second inequality follows by AM–GM applied to
(2−√2)√m+(√2−1)s/√m.

**Checks and attack.** A single unit step can be centered at ±1/2.
That is exactly the loss avoided by fact 1. Two almost equal steps
alone still allow centering. The long forced drift is essential. The
proof uses signs of magnitude one and need not work for larger arbitrary
real multipliers, which are allowed in Kintali's stronger coefficient model.
Using zero as a fresh offset after each concatenation would be invalid. Prefix zero is essential when a level is reached at the start of a child. The number of columns satisfies $1+L=(1+L_B r^t)(1+L_A)^t$, by counting at each level.

**Formal interpolation.** Set $m=2^k$ and $l=s-m$. The case $k=0$ uses the scalar construction for $l=0$ and a single product for $l=1$. For a tree starting with $2^{k+1}$ leaves, put $i=\min(l,2^k)$ splits in the left subtree and $j=l-i$ in the right. Both counts lie between zero and $2^k$. If $F(k,l)=(2^k+(\sqrt2-1)l)/\sqrt{2^k}$ then

$$[F(k,i)+F(k,j)]/\sqrt2=F(k+1,l).$$

Multiplying the two dimensions and doubling gives $2^{(2^k+i-1)+(2^k+j-1)+1}=2^{2^{k+1}+l-1}$. Inductively the root forces $aF(k,l)$, for each $0<a<1$. For every desired radius $0<r<F(k,l)$ take $a=r/F(k,l)$. In larger dimension, projecting a translated path onto the original coordinates preserves all required tests. See [Interpolate.lean](lean/Interpolate.lean), including the zero padding. This is a lower bound for a supremum. Attainment does not follow.

**Limit of this construction.** A full binary tree with $s$ scalar leaves at depths $d_i$ gives at most $\sum_i 2^{-d_i/2}\le\sqrt s$ by Cauchy–Schwarz since $\sum_i 2^{-d_i}=1$. The interpolation maximizes this particular sum. If the shallowest depth is $j$ and the greatest depth is $k\ge j+2$, collapse a deepest sibling pair and split a shallowest leaf. The gain is $(\sqrt2-1)(2^{-j/2}-2^{-(k-1)/2})>0$. There are only finitely many shapes with $s$ leaves. At a maximum the depths differ by at most one, giving the tree above. This limits the tree calculation alone.

## Dense sign vectors, arbitrary finite length

Before dividing the columns by $\sqrt d$, the exact bounds in dimensions 1 through 6 are respectively $1,2,2,3,4,4$. These are separate games in which every entry is a sign.

**Lower bounds.** A single column suffices in dimension one. In two take $(1,1),(1,-1)$. In four put all triples beginning with $+1$ in the rows. Every signing agrees with some row up to negation. For five, read the following ten columns from left to right.

```text
+++++  +++--  ++-+-  ++--+  +-+++  +-+--  +++++  +++--  ++++-  +++-+
```

For every one of the 1024 choices, some prefix has absolute value at least four in some row. To reproduce the finite proof, iterate through the ten-bit words, interpreting a zero as minus and a one as plus. For each word and each row start at zero, add the successive signed entries and record the largest absolute value, then maximize over rows. The minimum over the 1024 words is four. See `check_signs` in [verify.py](verify.py). Duplicate the first row to get the lower examples in dimensions three and six.

**Upper bounds.** The scalar case follows by opposing the sum. It suffices to prove the other bounds for $d=3,4,6$, since any word in two or five rows can be extended by repeating a row. Work before normalization throughout.

Each line in the following certificates gives a nonempty set $S$ of points with their opposites understood. A string specifies a vector, with a,b,c,d standing for $-1,-2,-3,-4$. Each point lies in the claimed closed cube. Start with the first line, the origin. For each line and each column $v$ beginning with $+1$, form

$$R(S,v)=\{e p + f v:p\in S,\ e,f\in\{-1,1\}\}.$$

The finite check is that some line $T$ in the same table has $gT\subseteq R(S,v)$ for a single signed coordinate permutation $g$. As $gT$ is already in the cube, there is no need to filter $R$. To check, start with the list of all $R$ and, for every $T$, permute the coordinates in every possible way and independently flip the coordinate signs. Cross off any $R$ containing the whole image. The remaining counts are zero for all three tables, out of 12, 48 and 544 respectively. The code in `check_upper` skips duplicate actions and uses the symmetry $R=-R$ to fix the first flip.

Dimension 3

```text
000
111
002 220
```

Dimension 4

```text
0000
1111
0002 2220
0022 2200
1aac 1a31 13a1 311a
2bbb 2b22 22b2 222b
```

Dimension 6

```text
000000
111111
000002
000022
000222 222000
1111ac 111131
000004 000040
0002bb 000222
00020d 000240 2220bb 222022
0022bb 002222
11a3ac 11a331 113aac 113a31
002bd0 002b0d 002b04 002b40
22b2bb 22b222 222bbb 222b22
02b2bb 02b222 022bbb 022b22
02b20d 02b240 022b0d 022b40 2004bb 200422 2040bb 204022
13c1ca 13c113 131cca 131c13 31a3ac 31a331 313aac 313a31
22b2d0 22b20d 22b204 22b240 222bd0 222b0d 222b04 222b40
```

Suppose the current legal endpoints include $hS$ and its negatives, where $h$ is a signed coordinate permutation. Apply the check to $h^{-1}v$, negated if necessary. It gives $hgT$ and its negatives as legal endpoints after the next input. Each point inherits an actual history, so induction covers every finite length. This is a computer-assisted proof with the entire certificate above.

**Attack.** Permuting each point of $T$ independently would break the induction. The check permutes the columns of the whole point table at once. Repeating a row is legitimate in the integer game. After normalization one must divide by the square root of the *new* dimension. No monotonicity of these normalized values is assumed. The check uses no horizon cutoff and makes no claim about the full Euclidean ball.
