import Mixed
namespace Plane
noncomputable section

variable (p : Params)

lemma mixed_exact {X Y W : ℝ} (hx : 0.969 < X) (hx' : X < 1.083)
    (hy : 0 ≤ Y) (hy' : Y < 0.245) (hw : 0 ≤ W)
    (ey : X^2 + p.q*Y^2 = p.M) (ew : (p.h-X)^2 + W^2 = 1) :
    (2*X-p.h)^2+(Y+W)^2 ≤ 1 := by
  have hh : p.h-p.x = p.c := by unfold Params.h Params.x; linarith only [p.eq]
  have h2 : p.a+2*(X-p.x) = 2*X-p.h := by unfold Params.h Params.x; linarith only [p.eq]
  have h3 : p.b+(Y-p.z)+(W-p.d) = Y+W := by unfold Params.z; ring
  have hc : p.c-(X-p.x) = p.h-X := by linarith only [hh]
  obtain ⟨gap,l,r⟩ := mixed_slope p ey hx hy hy'
  have hd : 0 ≤ p.d := by linarith only [p.hd.1]
  have hpos : 0 ≤ p.h-X := by linarith only [hx',(bounds p).2.2.2.2.1]
  have vv : (Y-p.z)*(W-p.d) ≤ 0 := by
    rcases le_total X p.x with i|i
    · have h1 : p.c^2 ≤ (p.h-X)^2 := by
        have hge : p.c ≤ p.h-X := by linarith only [i,hh]
        exact (sq_le_sq₀ (by linarith only [p.hc.1]) hpos).mpr hge
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (l i))
        (sub_nonpos.mpr ((sq_le_sq₀ hw hd).mp (by linarith only [p.v,ew,h1])))
    · have h1 : (p.h-X)^2 ≤ p.c^2 := by
        exact (sq_le_sq₀ hpos (by linarith only [p.hc.1])).mpr (by linarith only [i,hh])
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (r i))
        (sub_nonneg.mpr ((sq_le_sq₀ hd hw).mp (by linarith only [p.v,ew,h1])))
  have y := y_est p (A := X-p.x) (B := Y-p.z) (by simpa using ey)
  have w := w_est p (A := X-p.x) (C := W-p.d) (by rw [hc]; simpa using ew)
  rw [← h2, ← h3]
  linarith only [y,w,p.u,vv,sq_le_sq.mpr gap]

lemma mixed_pos {u v : V} (hu : Pin (shape p) u) (hv : disk v)
    (h : p.h ≤ u.1 + v.1) : K (shape p) (u-v) := by
  obtain ⟨_,hy,hx,hx'⟩ := pin_est hu
  have hh := (bounds p).2.2.2.2.1
  unfold disk at hv
  have hv' : v.1 ≤ 1 := by nlinarith only [hv,sq_nonneg v.2]
  rw [abs_of_pos (show 0 < u.1 by linarith only [h,hh,hv'])] at hx hx'
  have hq : 0 < p.q := by linarith only [(qbounds p).1]
  let Y := Real.sqrt ((p.M-u.1^2)/p.q)
  let W := Real.sqrt (1-(p.h-u.1)^2)
  have h0 := hu.2
  change u.1^2+p.q*u.2^2 ≤ p.M at h0
  have hu' : u.2^2 ≤ (p.M-u.1^2)/p.q :=
    (le_div_iff₀ hq).mpr (by linarith only [h0])
  have he : Y^2 = (p.M-u.1^2)/p.q := Real.sq_sqrt ((sq_nonneg _).trans hu')
  have hey : u.1^2+p.q*Y^2 = p.M := by rw [he,mul_div_cancel₀ _ hq.ne']; ring
  have hf : Pin (shape p) (u.1,Y) := by
    change 1 < u.1^2+Y^2 ∧ u.1^2+p.q*Y^2 ≤ p.M
    have hg := hu.1
    unfold N at hg
    exact ⟨by linarith only [he,hu',hg],hey.le⟩
  have hyy : |Y| < 0.245 := (pin_est hf).2.1
  have hwp : v.2^2 ≤ 1-(p.h-u.1)^2 := by
    nlinarith only [h,hx',hh,hv,show 0 < p.h-u.1 by linarith only [hh,hx'],
      show p.h-u.1 ≤ v.1 by linarith only [h]]
  have ew : W^2 = 1-(p.h-u.1)^2 := Real.sq_sqrt ((sq_nonneg _).trans hwp)
  have ye : 0 ≤ Y := Real.sqrt_nonneg _
  have we : 0 ≤ W := Real.sqrt_nonneg _
  have sol := mixed_exact p hx hx' ye ((le_abs_self _).trans_lt hyy) we hey
    (by linarith only [ew])
  have hax : |u.1-v.1| ≤ 2*u.1-p.h := by
    rw [abs_le]
    constructor <;> linarith only [h,hx,hv',(bounds p).2.2.2.2.2]
  have hay : |u.2-v.2| ≤ Y+W := by
    have ax := (sq_le_sq₀ (abs_nonneg u.2) ye).mp (by rw [sq_abs, he]; exact hu')
    have bx := (sq_le_sq₀ (abs_nonneg v.2) we).mp (by rw [sq_abs, ew]; exact hwp)
    exact (abs_sub _ _).trans (add_le_add ax bx)
  left
  change (u.1-v.1)^2+(u.2-v.2)^2 ≤ 1
  exact le_trans (add_le_add (sq_le_sq.mpr (hax.trans (le_abs_self _)))
    (sq_le_sq.mpr (hay.trans (le_abs_self _)))) sol

end
end Plane
