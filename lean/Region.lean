import Plane
import Mathlib.Tactic.LinearCombination
namespace Plane

noncomputable section
structure Shape where
  q : ℝ
  M : ℝ
  lo : 3.87 < q
  hi : q < 3.88
  cap : M < 1.172

def N (v : V) := v.1^2 + v.2^2
def dot (v w : V) := v.1*w.1 + v.2*w.2
def rot (v : V) : V := (v.2,v.1)
def Q (s : Shape) (v : V) := v.1^2 + s.q*v.2^2
def K (s : Shape) (v : V) := disk v ∨ Q s v ≤ s.M ∨ Q s (rot v) ≤ s.M
def Pin (s : Shape) (v : V) := 1 < N v ∧ Q s v ≤ s.M

@[simp] lemma rotrot (v : V) : rot (rot v) = v := rfl
lemma rotAdd (v w : V) : rot (v+w) = rot v + rot w := rfl
lemma rotSub (v w : V) : rot (v-w) = rot v - rot w := rfl
@[simp] lemma rotN (v : V) : N (rot v) = N v := add_comm _ _
@[simp] lemma negN (v : V) : N (-v) = N v := by simp [N]
@[simp] lemma rotDisk (v : V) : disk (rot v) ↔ disk v := by
  change N (rot v) ≤ 1 ↔ N v ≤ 1
  rw [rotN]
@[simp] lemma negDisk (v : V) : disk (-v) ↔ disk v := by simp [disk]
@[simp] lemma negK {s : Shape} {v : V} : K s (-v) ↔ K s v := by simp [K,Q,rot]
@[simp] lemma rotK {s : Shape} {v : V} : K s (rot v) ↔ K s v := by
  simp only [K,rotDisk,rotrot]
  tauto
lemma kind {s : Shape} {v : V} (h : K s v) : disk v ∨ Pin s v ∨ Pin s (rot v) := by
  by_cases hv : disk v
  · exact Or.inl hv
  have hx : 1 < N v := lt_of_not_ge hv
  rcases h with h | h | h
  · contradiction
  · exact Or.inr (Or.inl ⟨hx,h⟩)
  · exact Or.inr (Or.inr ⟨by simpa using hx,h⟩)

lemma pin_est {s : Shape} {u : V} (h : Pin s u) :
    N u ≤ 1.172 - 2.87 * u.2^2 ∧ |u.2| < 0.245 ∧ 0.969 < |u.1| ∧ |u.1| < 1.083 := by
  obtain ⟨hl,hu⟩ := h
  unfold Q at hu
  unfold N at *
  have he := mul_le_mul_of_nonneg_right s.lo.le (sq_nonneg u.2)
  have hv : u.2^2 < 0.245^2 := by linarith [s.cap]
  refine ⟨by linarith [s.cap],?_,?_,?_⟩
  · nlinarith [sq_abs u.2]
  · nlinarith [sq_abs u.1, abs_nonneg u.1]
  · nlinarith [sq_abs u.1,s.cap]

lemma norm_bound {s : Shape} {u : V} (h : K s u) : N u ≤ 1.172 := by
  rcases kind h with h|h|h
  · exact le_trans h (by norm_num : (1:ℝ) ≤ 1.172)
  · nlinarith [(pin_est h).1]
  · have h' := (pin_est h).1
    rw [rotN] at h'
    nlinarith [sq_nonneg (rot u).2]

lemma radius {s : Shape} {u : V} (h : K s u) : box 1.083 u := by
  have hh := norm_bound h
  unfold N at hh
  constructor <;> nlinarith [sq_abs u.1,sq_abs u.2]

lemma sq_id (u v : V) : N (u-v) = N u + N v - 2*dot u v := by simp [N,dot]; ring
lemma sq_plus (u v : V) : N (u+v) = N u + N v + 2*dot u v := by simp [N,dot]; ring
lemma dot_flip (u v : V) : dot v u = dot u v := by unfold dot; ring

lemma mmFlip {s : Shape} {u v : V} : Merge (K s) u v ↔ Merge (K s) v u := by
  unfold Merge
  rw [add_comm, ← neg_sub, negK]

lemma mmRot {s : Shape} {u v : V} : Merge (K s) (rot u) (rot v) ↔ Merge (K s) u v := by
  unfold Merge
  rw [← rotAdd, ← rotSub, rotK, rotK]

lemma mmNeg {s : Shape} {u v : V} : Merge (K s) u (-v) ↔ Merge (K s) u v := by
  unfold Merge
  rw [sub_neg_eq_add, ← sub_eq_add_neg, or_comm]

end
end Plane
