import Separate
namespace Plane
noncomputable section

lemma scalar_gap {r i j y z : ℝ}
    (hr : 1 ≤ r) (hr' : r ≤ 1.084) (hi : 0 < i) (hi' : i < 0.19)
    (hj : 0 < j) (hj' : j < 0.19) (hy : 1 < (r/2+i)^2+y^2)
    (hz : 1 < (r/2+j)^2+z^2) (hy' : (r/2-i)^2+y^2 ≤ 1) :
    |y|-|z| ≤ 0.95*(i+j) := by
  have a : 0.68 < |y| := by nlinarith [sq_abs y,abs_nonneg y]
  have b : 0.68 < |z| := by nlinarith [sq_abs z,abs_nonneg z]
  by_contra! h
  have h1 := mul_lt_mul_of_pos_right h (show 0 < |y|+|z| by linarith)
  have h2 := mul_lt_mul_of_pos_left (show 1.36 < |y|+|z| by linarith)
    (show 0 < 0.95*(i+j) by positivity)
  have h3 := mul_lt_mul_of_pos_right (show r+j-i < 1.274 by linarith)
    (show 0 < i+j by positivity)
  linarith only [hy',hz,h1,h2,h3,sq_abs y,sq_abs z,hi,hj]

lemma transverse {r i j y z : ℝ}
    (hr : 1 ≤ r) (hr' : r ≤ 1.084) (hi : 0 < i) (hi' : i < 0.19)
    (hj : 0 < j) (hj' : j < 0.19) (hy : 1 < (r/2+i)^2+y^2)
    (hz : 1 < (r/2+j)^2+z^2) (hy' : (r/2-i)^2+y^2 ≤ 1)
    (hz' : (r/2-j)^2+z^2 ≤ 1) (h : y*z < 0) :
    (y+z)^2 ≤ (0.95*(i+j))^2 := by
  have h1 := scalar_gap hr hr' hi hi' hj hj' hy hz hy'
  have h2 := scalar_gap hr hr' hj hj' hi hi' hz hy hz'
  have a : (y+z)^2 = (|y|-|z|)^2 := by
    have ha := abs_of_neg h
    rw [abs_mul] at ha
    linarith only [ha,sq_abs y,sq_abs z]
  rw [a]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h1)
    (show 0 ≤ 0.95*(i+j)+(|y|-|z|) by linarith)]

lemma finish_gap {s : Shape} {u p : V} {r E : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 1.084)
    (he : 0 < E) (he' : E ≤ 0.38) (hn : N u = r^2)
    (hd : dot u p = r*E) (hp : N p ≤ 1.9025*E^2) (hu : Q s u ≤ s.M) :
    K s (u-p) := by
  by_cases hl : 0.1 ≤ E
  · left
    change N _ ≤ 1
    rw [sq_id,hn,hd]
    have h := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr he')
    have h' := mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 1.084+r-2*E by linarith)
    linarith
  · right; left
    have h1 : 0 ≤ r*(1.38*E) := by have hr0 : 0 < r := by linarith
                                   positivity
    have h2 : N p ≤ (1.38*E)^2 := by nlinarith
    have hlw := ell_lower s h1 hn h2
    rw [ellipse_diff]
    have hc := ell_cap s p
    have h3 := mul_le_mul_of_nonneg_right hr he.le
    nlinarith only [hc,hlw,hp,hu,hd,h3,he,hl]

lemma proj_gap {s : Shape} {e g j : V} {r t : ℝ}
    (he : N e = 1) (hg : N g = 1) (hj : N j = 1)
    (hr : 1 ≤ r) (hr' : r ≤ 1.084)
    (ht : 0.82 < t) (ht' : t ≤ 1)
    (ha : 0 ≤ dot e g) (ha' : |dot e g| < r/2)
    (hb : |dot e j| ≤ 0.542) (hc : |dot g j| ≤ 0.5)
    (h : Far s (mulV r e) (mulV t g)) :
    let i := r/2-t*dot e g
    0 < i ∧ i < 0.19 ∧ 1 < (r/2+i)^2 + (t*cross e g)^2 ∧
      (r/2-i)^2 + (t*cross e g)^2 ≤ 1 := by
  rw [abs_of_nonneg ha] at ha'
  have ht0 : 0 < t := by linarith
  have h1 : 0.44 < dot e g := by
    by_contra! hx
    have := gram_test he hg hj (show |dot e g| ≤ 0.44 by rwa [abs_of_nonneg ha]) hb hc
    norm_num at this
  have h2 := comps e g
  rw [he,hg] at h2
  have h3 := h.gt
  rw [sq_id,normMul,normMul,dotMul,he,hg] at h3
  have h4 := congrArg (fun x : ℝ => x*t^2) h2
  dsimp only
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · linarith only [h3,h4]
  · nlinarith only [ht0,ht',h4]

end
end Plane
