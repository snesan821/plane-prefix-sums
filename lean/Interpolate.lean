import Amplify
import Mathlib.Data.Fintype.Sum

namespace Amp
noncomputable section

/-- Split l of the 2^k leaves once more. -/
def score (k l : ℕ) : ℝ :=
  (2^k + (Real.sqrt 2 - 1) * l) / Real.sqrt (2^k)

lemma split_score (k i j : ℕ) :
    (score k i + score k j) / Real.sqrt 2 = score (k+1) (i+j) := by
  unfold score
  rw [← add_div, pow_succ, Real.sqrt_mul (by positivity)]
  push_cast
  ring

lemma tree (k l : ℕ) (hl : l ≤ 2^k) (a : ℝ) (ha : 0 < a) (hu : a < 1) :
    Hard (ι := Fin (2^(2^k + l - 1))) (a * score k l) := by
  induction k generalizing l with
  | zero =>
    have hr : 0 < Real.sqrt 2 := rootpos
    simp only [pow_zero] at hl
    rcases (show l = 0 ∨ l = 1 by omega) with rfl|rfl
    · simpa [score] using base a ha hu
    · have e : score 0 1 = Real.sqrt 2 := by simp [score]
      rw [e]
      apply powers 1
      · exact mul_pos ha hr
      · simpa using mul_lt_mul_of_pos_right hu hr
  | succ k ih =>
    let i := min l (2^k)
    let j := l - i
    have hi : i ≤ 2^k := min_le_right _ _
    have hj : j ≤ 2^k := by rw [pow_succ] at hl; unfold j i; omega
    have hl' : i+j = l := by unfold j i; omega
    let I := Fin (2^(2^k + i - 1))
    let J := Fin (2^(2^k + j - 1))
    have hI : Nonempty I := ⟨⟨0, by positivity⟩⟩
    have hJ : Nonempty J := ⟨⟨0, by positivity⟩⟩
    have card : Fintype.card (J × I × Bool) = 2^(2^(k+1) + l - 1) := by
      simp only [I, J, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      rw [← mul_assoc, ← pow_add, ← pow_succ]
      congr 1
      rw [pow_succ]
      have : 0 < 2^k := by positivity
      omega
    have h := product_rule I J _ _ (ih i hi) (ih j hj)
    rw [← mul_add, mul_div_assoc, split_score, hl'] at h
    exact rename (Fintype.equivFinOfCardEq card) _ h

lemma pad {m n : ℕ} {a : ℝ} (hm : m ≤ n) (h : Hard (ι := Fin m) a) :
    Hard (ι := Fin n) a := by
  let I := Fin m ⊕ Fin (n-m)
  have card : Fintype.card I = n := by simp [I, Nat.add_sub_of_le hm]
  apply rename (Fintype.equivFinOfCardEq card)
  obtain ⟨w, hw, hp⟩ := h
  let lift (v : Fin m → ℝ) : I → ℝ := Sum.elim v (fun _ => 0)
  refine ⟨w.map lift, ?_, ?_⟩
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    simpa [I, Fintype.sum_sum_type, lift] using hw u hu
  · intro p hb
    apply hp (p ∘ Sum.inl)
    clear hw hp
    induction w generalizing p with
    | nil =>
      rw [List.map_nil, bounded] at hb
      exact fun i => hb (.inl i)
    | cons v w ih =>
      rw [List.map_cons, bounded] at hb
      rw [bounded]
      refine ⟨fun i => hb.1 (.inl i), ?_⟩
      rcases hb.2 with t | t
      · exact Or.inl (ih _ t)
      · exact Or.inr (ih _ t)

/-- For every larger dimension and every strict lower target, even with offsets. -/
theorem interpolate (k l d : ℕ) (hl : l ≤ 2^k) (hd : 2^(2^k + l - 1) ≤ d)
    (r : ℝ) (hr : 0 < r) (hs : r < score k l) : Hard (ι := Fin d) r := by
  have pos := hr.trans hs
  have h := tree k l hl (r / score k l) (div_pos hr pos) ((div_lt_one pos).mpr hs)
  rw [div_mul_cancel₀ _ pos.ne'] at h
  exact pad hd h

#print axioms interpolate
end
end Amp
