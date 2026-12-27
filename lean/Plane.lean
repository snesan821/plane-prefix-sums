import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Plane

abbrev V := ℝ × ℝ
def disk (v : V) : Prop := v.1^2 + v.2^2 ≤ 1
def box (h : ℝ) (v : V) : Prop := |v.1| < h ∧ |v.2| < h

/-- A finite signed walk with prescribed order, including its starting point. -/
def Walk (h : ℝ) (p : V) : List V → Prop
  | [] => box h p
  | v :: vs => box h p ∧ (Walk h (p + v) vs ∨ Walk h (p - v) vs)

structure Params where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 39024 / 100000 < a ∧ a < 39025 / 100000
  hb : 92071 / 100000 < b ∧ b < 92072 / 100000
  hc : 64663 / 100000 < c ∧ c < 64664 / 100000
  hd : 76280 / 100000 < d ∧ d < 76281 / 100000
  u : a^2 + b^2 = 1
  v : c^2 + d^2 = 1
  eq : b+d = a+2*c
  opt : b*c = 2*a*d

def Exact (h : ℝ) : Prop :=
  (∀ vs, (∀ v ∈ vs, disk v) → Walk h 0 vs) ∧
  (∀ t : ℝ, 0 ≤ t → t < h → ∃ vs, (∀ v ∈ vs, disk v) ∧ ¬ Walk t 0 vs)

def Claim : Prop := ∃ p : Params, Exact (p.b + p.d)


theorem head {h : ℝ} {p : V} {vs : List V} (s : Walk h p vs) : box h p := by
  cases vs <;> simp only [Walk] at s
  · exact s
  · exact s.1

theorem reverseSigns {h : ℝ} {p : V} {vs : List V} (s : Walk h p vs) :
    Walk h (-p) vs := by
  have negBox : ∀ q, box h q → box h (-q) := by
    intro q hq
    simpa [box] using hq
  induction vs generalizing p with
  | nil => exact negBox p s
  | cons v vs ih =>
    rw [Walk] at s ⊢
    refine ⟨negBox p s.1, ?_⟩
    rcases s.2 with h1 | h1
    · right
      rw [sub_eq_add_neg, ← neg_add]
      exact ih h1
    · left
      rw [add_comm, ← sub_eq_add_neg, ← neg_sub]
      exact ih h1

def drift (c d δ : ℝ) : ℕ → List V
  | 0 => []
  | n+1 => (c-δ, -d) :: (c, -d) :: drift c d δ n

lemma forced (p : Params) {δ k : ℝ} (hp : 0 < δ) (ht : k < p.b+p.d-δ)
    (n : ℕ) (X : ℝ) (hX : p.a+p.c ≤ X)
    (s : Walk k (X,p.b-p.d) (drift p.c p.d δ n)) :
    X + n * δ < k := by
  induction n generalizing X with
  | zero => simpa using (abs_lt.mp (head s).1).2
  | succ n ih =>
    rw [drift, Walk] at s
    rcases s.2 with bad | nextStep
    · have hx := (abs_lt.mp (head bad).1).2
      simp only [Prod.fst_add] at hx
      linarith [p.eq]
    rw [Walk] at nextStep
    rcases nextStep.2 with more | bad
    · rw [show ((X,p.b-p.d) : V) - (p.c-δ,-p.d) + (p.c,-p.d) =
          (X+δ, p.b-p.d) by ext <;> simp <;> ring] at more
      have := ih (X+δ) (by linarith) more
      rw [Nat.cast_succ]
      linarith
    · have hy := (abs_lt.mp (head bad).2).2
      simp only [Prod.snd_sub] at hy
      linarith

theorem lower (p : Params) (k : ℝ) (_hk : 0 ≤ k) (ht : k < p.b+p.d) :
    ∃ vs, (∀ v ∈ vs, disk v) ∧ ¬ Walk k 0 vs := by
  let δ := min p.c (p.b+p.d-k) / 2
  have hpos : 0 < δ := by
    unfold δ
    exact half_pos (lt_min (by linarith [p.hc.1]) (by linarith))
  have hd : δ ≤ p.c := by unfold δ; linarith [min_le_left p.c (p.b+p.d-k), p.hc.1]
  have hδ : k < p.b+p.d-δ := by unfold δ; linarith [min_le_right p.c (p.b+p.d-k)]
  obtain ⟨n, hn⟩ := exists_nat_gt (p.c / δ)
  have hlarge := (div_lt_iff₀ hpos).mp hn
  refine ⟨(p.a,p.b) :: (p.c,-p.d) :: drift p.c p.d δ n, ?_, ?_⟩
  · have h1 : disk (p.a,p.b) := p.u.le
    have h2 : disk (p.c,-p.d) := by simp [disk, p.v]
    have h3 : disk (p.c-δ,-p.d) := by
      simp only [disk, neg_sq]
      nlinarith [p.v]
    suffices ∀ m, ∀ v ∈ drift p.c p.d δ m, disk v by
      simpa only [List.forall_mem_cons] using And.intro h1 (And.intro h2 (this n))
    intro m
    induction m with
    | zero => simp [drift]
    | succ m ih => simp only [drift, List.forall_mem_cons]; exact ⟨h3, h2, ih⟩
  · intro s
    rw [Walk, zero_add, zero_sub] at s
    have s' : Walk k (p.a,p.b) ((p.c,-p.d) :: drift p.c p.d δ n) :=
      s.2.elim id (fun h => by simpa using reverseSigns h)
    rw [Walk] at s'
    rcases s'.2 with good | bad
    · have := forced p hpos hδ n (p.a+p.c) le_rfl (by
        simpa [Prod.mk_add_mk, sub_eq_add_neg] using good)
      linarith [p.eq]
    · have := (abs_lt.mp (head bad).2).2
      simp only [Prod.snd_sub] at this
      linarith


def Merge (K : V → Prop) (u v : V) : Prop := K (u+v) ∨ K (u-v)

structure Geometry (h : ℝ) (K : V → Prop) : Prop where
  base : ∀ v, disk v → K v
  neg : ∀ v, K v → K (-v)
  bound : ∀ v, K v → box h v
  fold : ∀ u v, K u → K v → ¬ box h (u+v) → K (u-v)
  triple : ∀ u v w, K u → K v → disk w → Merge K u v ∨ Merge K u w ∨ Merge K v w

theorem upper {h : ℝ} {K : V → Prop} (G : Geometry h K) (vs : List V)
    (hvs : ∀ w ∈ vs, disk w) : Walk h 0 vs := by
  have h0 := G.base 0 (by simp [disk])
  suffices ∀ u v, K u → K v → box h (u+v) → box h (u-v) →
      Walk h (u+v) vs ∨ Walk h (u-v) vs by
    simpa using this 0 0 h0 h0 (by simpa using G.bound 0 h0) (by simpa using G.bound 0 h0)
  induction vs with
  | nil => exact fun _ _ _ _ a _ => Or.inl a
  | cons w ws ih =>
    intro u v hu hv hp hm
    rw [List.forall_mem_cons] at hvs
    specialize ih hvs.2
    have one : ∀ x, K x → Walk h x ws := by
      intro x hx
      simpa using ih x 0 hx h0 (by simpa using G.bound x hx) (by simpa using G.bound x hx)
    have two : ∀ x y, K x → K y → Walk h (x+y) ws ∨ Walk h (x-y) ws := by
      intro x y hx hy
      by_cases p : box h (x+y)
      · by_cases m : box h (x-y)
        · exact ih x y hx hy p m
        left
        have := G.fold x (-y) hx (G.neg y hy) (by simpa [sub_eq_add_neg] using m)
        exact one _ (by simpa using this)
      exact Or.inr (one _ (G.fold x y hx hy p))
    have hw := G.base w hvs.1
    rw [Walk, Walk]
    rcases G.triple u v w hu hv hvs.1 with (a|a)|(a|a)|(a|a)
    · exact Or.inl ⟨hp, two _ _ a hw⟩
    · exact Or.inr ⟨hm, two _ _ a hw⟩
    · rcases two _ _ a hv with b | b
      · exact Or.inl ⟨hp, Or.inl (by rwa [show u+v+w = u+w+v by abel])⟩
      · exact Or.inr ⟨hm, Or.inl (by rwa [show u-v+w = u+w-v by abel])⟩
    · rcases two _ _ a hv with b | b
      · exact Or.inl ⟨hp, Or.inr (by rwa [show u+v-w = u-w+v by abel])⟩
      · exact Or.inr ⟨hm, Or.inr (by rwa [show u-v-w = u-w-v by abel])⟩
    · rcases two _ _ hu a with b | b
      · exact Or.inl ⟨hp, Or.inl (by rwa [show u+v+w = u+(v+w) by abel])⟩
      · exact Or.inr ⟨hm, Or.inr (by rwa [show u-v-w = u-(v+w) by abel])⟩
    · rcases two _ _ hu a with b | b
      · exact Or.inl ⟨hp, Or.inr (by rwa [show u+v-w = u+(v-w) by abel])⟩
      · exact Or.inr ⟨hm, Or.inl (by rwa [show u-v+w = u-(v-w) by abel])⟩

theorem exact_of_geometry (p : Params) {K : V → Prop}
    (G : Geometry (p.b+p.d) K) : Exact (p.b+p.d) :=
  ⟨upper G, lower p⟩

#print axioms exact_of_geometry


noncomputable def value (t : ℝ) : ℝ :=
  t / Real.sqrt (1+t^2) + t / Real.sqrt (4+t^2)

theorem cubic_params : ∃ t : ℝ, 2 < t ∧ t < 3 ∧ t^3 - 2*t^2 - 2 = 0 ∧
    ∃ p : Params, p.b + p.d = value t ∧ p.c = 2 / Real.sqrt (4+t^2) := by
  let f : ℝ → ℝ := fun t => t^3 - 2*t^2 - 2
  let l := (23593040859 : ℝ)/10^10
  let u := (23593040860 : ℝ)/10^10
  have hcont : Continuous f :=
    ((continuous_id.pow 3).sub (continuous_const.mul (continuous_id.pow 2))).sub continuous_const
  obtain ⟨t, ⟨hl,hu⟩, ht⟩ := intermediate_value_Icc (show l ≤ u by norm_num [l,u])
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc (f l) (f u) by
      constructor <;> norm_num [f,l,u])
  unfold f at ht
  unfold l at hl
  unfold u at hu
  let A := Real.sqrt (1+t^2)
  let C := Real.sqrt (4+t^2)
  have hA : A^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have hC : C^2 = 4+t^2 := Real.sq_sqrt (by positivity)
  have ha : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have t2 := sq_le_sq₀ (show (0:ℝ) ≤ 23593040859/10^10 by norm_num)
    (show 0 ≤ t by linarith) |>.mpr hl
  have t3 := sq_le_sq₀ (show 0 ≤ t by linarith)
    (show (0:ℝ) ≤ 23593040860/10^10 by norm_num) |>.mpr hu
  have a₁ : 25624823/10^7 < A := by nlinarith only [ha,hA,t2]
  have a₂ : A < 25624824/10^7 := by nlinarith only [ha,hA,t3]
  have c₁ : 30929461/10^7 < C := by nlinarith only [hc,hC,t2]
  have c₂ : C < 30929462/10^7 := by nlinarith only [hc,hC,t3]
  have sq : ((t-1)*C)^2 = ((4-t)*A)^2 := by
    rw [mul_pow,mul_pow,hA,hC]
    linarith only [ht]
  have lin : (t-1)*C = (4-t)*A := by
    have g := mul_pos (show 0 < t-1 by linarith only [hl]) hc
    have k := mul_pos (show 0 < 4-t by linarith only [hu]) ha
    nlinarith only [sq,g,k]
  refine ⟨t, by linarith only [hl], by linarith only [hu], ht,
    ⟨1/A,t/A,2/C,t/C,?_,?_,?_,?_,?_,?_,?_,?_⟩, rfl, rfl⟩
  · rw [lt_div_iff₀ ha, div_lt_iff₀ ha]
    constructor <;> linarith only [a₁,a₂]
  · rw [lt_div_iff₀ ha, div_lt_iff₀ ha]
    constructor <;> linarith only [a₁,a₂,hl,hu]
  · rw [lt_div_iff₀ hc, div_lt_iff₀ hc]
    constructor <;> linarith only [c₁,c₂]
  · rw [lt_div_iff₀ hc, div_lt_iff₀ hc]
    constructor <;> linarith only [c₁,c₂,hl,hu]
  · field_simp
    linarith only [hA]
  · field_simp
    linarith only [hC]
  · field_simp
    linarith only [lin]
  · field_simp

theorem params_exist : Nonempty Params := by
  obtain ⟨_, _, _, _, p, _⟩ := cubic_params
  exact ⟨p⟩

#print axioms params_exist

end Plane
