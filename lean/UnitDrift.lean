import Printed

namespace Plane
noncomputable section

/-- With n pairs left, the next horizontal gain is c / 2^n. -/
def gain (p : Params) (n : ℕ) := p.c / 2^n

def height (p : Params) (n : ℕ) :=
  Real.sqrt (1 - (p.c - gain p n)^2)

def pairs (p : Params) : ℕ → List V
  | 0 => []
  | n+1 => (p.c - gain p (n+1), -height p (n+1)) :: (p.c,-p.d) :: pairs p n

lemma tall (p : Params) (n : ℕ) :
    p.d ≤ height p n ∧ (p.c - gain p n)^2 + height p n ^ 2 = 1 := by
  have hc : 0 < p.c := by linarith [p.hc.1]
  have hg : 0 < gain p n := by unfold gain; positivity
  have hs : gain p n ≤ p.c := by
    unfold gain
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right hc.le (one_le_pow₀ (by norm_num))
  have he : p.d^2 ≤ 1 - (p.c - gain p n)^2 := by nlinarith [p.v]
  have sq : height p n ^ 2 = 1 - (p.c - gain p n)^2 :=
    Real.sq_sqrt ((sq_nonneg _).trans he)
  have hn : 0 ≤ height p n := Real.sqrt_nonneg _
  exact ⟨by nlinarith, by linarith⟩

lemma escape (p : Params) (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) (X Y : ℝ)
    (hx : p.a + p.c + gain p n - δ ≤ X) (hy : p.b - p.d ≤ Y) :
    ¬ Walk (p.b+p.d-δ) (X,Y) (pairs p n) := by
  induction n generalizing X Y with
  | zero =>
    intro h
    have h' := (abs_lt.mp (head h).1).2
    simp only [gain, pow_zero, div_one] at hx
    linarith [p.eq]
  | succ n ih =>
    intro h
    have ht := (tall p (n+1)).1
    rw [pairs, Walk] at h
    rcases h.2 with bad | nextStep
    · have h' := (abs_lt.mp (head bad).1).2
      simp only [Prod.fst_add] at h'
      linarith [p.eq]
    rw [Walk] at nextStep
    rcases nextStep.2 with good | bad
    · have dg : gain p n = 2 * gain p (n+1) := by
        unfold gain
        rw [pow_succ]
        ring
      exact ih (X - (p.c - gain p (n+1)) + p.c) (Y - -height p (n+1) + -p.d)
        (by linarith) (by linarith) good
    · have h' := (abs_lt.mp (head bad).2).2
      simp only [Prod.snd_sub] at h'
      linarith

/-- A fixed finite word of unit vectors. One more pair halves the deficit. -/
theorem unit_drift (p : Params) (n : ℕ) :
    ∃ vs : List V, vs.length = 2*n + 2 ∧
      (∀ v ∈ vs, v.1^2 + v.2^2 = 1) ∧
      ∀ ε : ℕ → Bool, ∃ q ∈ prefixes ε 0 vs,
        p.b + p.d - p.c/2^n ≤ max |q.1| |q.2| := by
  have hc : 0 < p.c := by linarith [p.hc.1]
  have hg : 0 ≤ gain p n := by unfold gain; positivity
  refine ⟨(p.a,p.b) :: (p.c,-p.d) :: pairs p n, ?_, ?_, ?_⟩
  · have len (m : ℕ) : (pairs p m).length = 2*m := by
      induction m with
      | zero => simp [pairs]
      | succ m ih => simp [pairs, ih]; omega
    simp only [List.length_cons, len]
  · have units (m : ℕ) : ∀ v ∈ pairs p m, v.1^2 + v.2^2 = 1 := by
      induction m with
      | zero => simp [pairs]
      | succ m ih =>
        simp only [pairs, List.forall_mem_cons, neg_sq]
        exact ⟨(tall p _).2, p.v, ih⟩
    simp only [List.forall_mem_cons, neg_sq]
    exact ⟨p.u, p.v, units n⟩
  · intro ε
    by_contra! fail
    have h := (witnessed _ _).mpr ⟨ε, fail⟩
    rw [Walk, zero_add, zero_sub] at h
    have h' : Walk (p.b+p.d-gain p n) (p.a,p.b) ((p.c,-p.d) :: pairs p n) :=
      h.2.elim id (fun s => by simpa [gain] using reverseSigns s)
    rw [Walk] at h'
    rcases h'.2 with good | bad
    · exact escape p _ hg n (p.a+p.c) (p.b + -p.d) (by linarith) (by linarith) good
    · have h'' := (abs_lt.mp (head bad).2).2
      simp only [Prod.snd_sub] at h''
      linarith

/-- The lower example in the notation of the sharp value theorem. -/
theorem sharp_unit (t : ℝ) (ht : 2 < t) (heq : t^3 - 2*t^2 - 2 = 0) (n : ℕ) :
    ∃ vs : List V, vs.length = 2*n + 2 ∧
      (∀ v ∈ vs, v.1^2 + v.2^2 = 1) ∧
      ∀ ε : ℕ → Bool, ∃ q ∈ prefixes ε 0 vs,
        value t - (2 / Real.sqrt (4+t^2)) / 2^n ≤ max |q.1| |q.2| := by
  obtain ⟨s, hs, _, es, p, hv, hc⟩ := cubic_params
  obtain ⟨_, _, _, _, unique, _⟩ := sharp
  have hst := (unique s hs es).trans (unique t ht heq).symm
  subst s
  rw [← hv, ← hc]
  exact unit_drift p n

#print axioms unit_drift
#print axioms sharp_unit
end
end Plane
