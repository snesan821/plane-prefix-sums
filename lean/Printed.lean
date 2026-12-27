import ExactPlane

namespace Plane

/-- The initial point and every successive prefix, in order, with one sign function. -/
def prefixes (ε : ℕ → Bool) (p : V) : List V → List V
  | [] => [p]
  | v :: vs => p :: prefixes (fun n => ε (n+1)) (if ε 0 then p + v else p - v) vs

def controlled (r : ℝ) (p : V) (vs : List V) : Prop :=
  ∃ ε : ℕ → Bool, ∀ q ∈ prefixes ε p vs, max |q.1| |q.2| ≤ r

def universal (r : ℝ) : Prop :=
  ∀ vs, (∀ v ∈ vs, disk v) → controlled r 0 vs

theorem witnessed {r : ℝ} (p : V) (vs : List V) :
    Walk r p vs ↔ ∃ ε : ℕ → Bool, ∀ q ∈ prefixes ε p vs, max |q.1| |q.2| < r := by
  induction vs generalizing p with
  | nil => simp [Walk, box, prefixes, max_lt_iff]
  | cons v vs ih =>
    simp only [Walk, box, ih, prefixes, List.forall_mem_cons, max_lt_iff]
    constructor
    · rintro ⟨hp, ⟨ε,h⟩ | ⟨ε,h⟩⟩
      · exact ⟨fun n => match n with | 0 => true | i+1 => ε i, hp, h⟩
      · exact ⟨fun n => match n with | 0 => false | i+1 => ε i, hp, h⟩
    · rintro ⟨ε,hp,h⟩
      refine ⟨hp, ?_⟩
      cases hε : ε 0
      · exact Or.inr ⟨fun n => ε (n+1), by simpa [hε] using h⟩
      · exact Or.inl ⟨fun n => ε (n+1), by simpa [hε] using h⟩

theorem closed_iff {h : ℝ} (H : Exact h) {r : ℝ} (hr : 0 ≤ r) :
    universal r ↔ h ≤ r := by
  constructor
  · intro u
    by_contra! bad
    obtain ⟨vs, hd, no⟩ := H.2 ((h+r)/2) (by linarith) (by linarith)
    obtain ⟨ε, ok⟩ := u vs hd
    apply no
    apply (witnessed _ _).mpr
    exact ⟨ε, fun q hq => lt_of_le_of_lt (ok q hq) (by linarith)⟩
  · intro hle vs hd
    obtain ⟨ε, good⟩ := (witnessed _ _).mp (H.1 vs hd)
    exact ⟨ε, fun q hq => le_trans (good q hq).le hle⟩

/-- The printed optimal closed radius and the strengthening at its endpoint. -/
theorem sharp :
    ∃ t : ℝ, 2 < t ∧ t < 3 ∧ t^3 - 2*t^2 - 2 = 0 ∧
      (∀ s : ℝ, 2 < s → s^3 - 2*s^2 - 2 = 0 → s = t) ∧
      (∀ r : ℝ, 0 ≤ r → (universal r ↔ value t ≤ r)) ∧
      (∀ vs, (∀ v ∈ vs, disk v) → ∃ ε : ℕ → Bool,
        ∀ q ∈ prefixes ε 0 vs, max |q.1| |q.2| < value t) := by
  obtain ⟨t, ht, hu, heq, p, hp, _⟩ := cubic_params
  have H : Exact (value t) := hp ▸ exact_value p
  refine ⟨t, ht, hu, heq, ?_, fun _ hr => closed_iff H hr,
    fun vs hd => (witnessed _ _).mp (H.1 vs hd)⟩
  intro s hs hseq
  have pos : 0 < s*(s-2) + t*(t-2) + s*t := by
    have ps : 0 < s := by linarith
    have pt : 0 < t := by linarith
    exact add_pos (add_pos (mul_pos ps (by linarith)) (mul_pos pt (by linarith)))
      (mul_pos ps pt)
  have hz : (s-t)*(s*(s-2) + t*(t-2) + s*t) = 0 := by linarith only [heq, hseq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt pos))

#print axioms sharp
end Plane
