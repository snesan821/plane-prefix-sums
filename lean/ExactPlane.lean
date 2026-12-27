import Triple
import DiskFold
import MixedFold
namespace Plane
noncomputable section

variable (p : Params)

lemma fold_hi {u v : V} (hu : K (shape p) u) (hv : K (shape p) v)
    (h : p.h ≤ u.1 + v.1) : K (shape p) (u-v) := by
  have hb := (bounds p).2.2.2.2.1
  have h1 := (abs_lt.mp (radius hu).1).2
  have h2 := (abs_lt.mp (radius hv).1).2
  have hor {w : V} (hw : K (shape p) w) (hw' : 0.6 < w.1) :
      disk w ∨ Pin (shape p) w := by
    rcases kind hw with hw|hw|hw
    · exact Or.inl hw
    · exact Or.inr hw
    · have hbad : |w.1| < 0.245 := (pin_est hw).2.1
      linarith [le_abs_self w.1]
  rcases hor hu (by linarith) with a|a <;> rcases hor hv (by linarith) with b|b
  · exact disks_pos p a b h
  · rw [← neg_sub,negK]
    exact mixed_pos p b a (by linarith)
  · exact mixed_pos p a b h
  · have ax := (pin_est a).2
    have bx := (pin_est b).2
    have gx : |u.1-v.1| ≤ 0.114 := by
      rw [abs_of_pos (show 0 < u.1 by linarith)] at ax
      rw [abs_of_pos (show 0 < v.1 by linarith)] at bx
      rw [abs_le]
      constructor <;> linarith [ax.2.1, bx.2.1]
    have gy : |u.2-v.2| ≤ 0.49 := by linarith [ax.1,bx.1,abs_sub u.2 v.2]
    left
    change (u.1-v.1)^2 + (u.2-v.2)^2 ≤ 1
    exact le_trans (add_le_add (sq_le_sq.mpr (gx.trans (le_abs_self _)))
      (sq_le_sq.mpr (gy.trans (le_abs_self _)))) (by norm_num)

lemma fold_axis {u v : V} (hu : K (shape p) u) (hv : K (shape p) v)
    (h : p.h ≤ |u.1 + v.1|) : K (shape p) (u-v) := by
  rcases le_abs.mp h with h|h
  · exact fold_hi p hu hv h
  · have hf := fold_hi p (negK.mpr hu) (negK.mpr hv)
      (by simp only [Prod.fst_neg]; linarith)
    rwa [neg_sub_neg, ← neg_sub, negK] at hf

lemma geometry : Geometry p.h (K (shape p)) where
  base _ hd := Or.inl hd
  neg _ := negK.mpr
  bound _ hk := by
    have h : 1.083 < p.h := by linarith [(bounds p).2.2.2.2.1]
    exact ⟨(radius hk).1.trans h,(radius hk).2.trans h⟩
  fold u v hu hv h := by
    by_cases ha : |u.1+v.1| < p.h
    · have hb : p.h ≤ |u.2+v.2| := le_of_not_gt fun hm => h ⟨ha,hm⟩
      exact rotK.mp (fold_axis p (rotK.mpr hu) (rotK.mpr hv) hb)
    exact fold_axis p hu hv (le_of_not_gt ha)
  triple := triple (shape p)

theorem exact_value : Exact (p.b+p.d) := exact_of_geometry p (geometry p)

theorem main : Claim := by
  obtain ⟨q⟩ := params_exist
  exact ⟨q, exact_value q⟩

#print axioms main

end
end Plane
