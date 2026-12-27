import Angles
namespace Plane
noncomputable section

lemma large_cos {s : Shape} {e g : V} {r t : ℝ} (he : N e = 1) (hg : N g = 1)
    (hr : 0 < r) (hr' : r ≤ 1.084) (ht : 0.2 ≤ t) (ht' : t ≤ 1)
    (h : Far s (mulV r e) (mulV t g)) : |dot e g| < r/2 := by
  have hm := margin hr (by linarith) he hg h
  by_contra! hge
  have ha := mul_le_mul_of_nonneg_left hge (show 0 ≤ r*t from mul_nonneg hr.le (by linarith))
  have hb := mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1+t-r^2 by nlinarith)
  linarith

lemma short_fail {s : Shape} {e g : V} {r t : ℝ} (he : N e = 1) (hg : N g = 1)
    (hr : 1 ≤ r) (ht : 0 < t) (ht' : t < 0.2) (ha : 0.78 < dot e g)
    (hu : Q s (mulV r e) ≤ s.M)
    (h : Far s (mulV r e) (mulV t g)) : False := by
  have eu : N (mulV r e) = r^2 := by rw [normMul,he,mul_one]
  have ev : N (mulV t g) = t^2 := by rw [normMul,hg,mul_one]
  have hr0 : 0 < r := by linarith
  have hl := ell_lower s (mul_pos hr0 ht).le eu ev.le
  rw [dotMul] at hl
  have hm := h.avoid
  rw [ellipse_diff] at hm
  have hb := ell_cap s (mulV t g)
  rw [ev] at hb
  have h1 := mul_lt_mul_of_pos_left ha (mul_pos hr0 ht)
  have h2 := mul_le_mul_of_nonneg_right hr ht.le
  nlinarith only [hu,hl,hm,hb,h1,h2,mul_lt_mul_of_pos_left ht' ht,ht]

lemma long_one {s : Shape} {e g j : V} {r t k : ℝ}
    (he : N e = 1) (hg : N g = 1) (hj : N j = 1)
    (hr : 1 ≤ r) (hr' : r ≤ 1.084)
    (ht : 0 < t) (hk : 0 < k) (hk' : k ≤ 1)
    (ha : 0 ≤ dot e g) (hu : Q s (mulV r e) ≤ s.M)
    (h : Far s (mulV r e) (mulV t g)) (i : Far s (mulV r e) (mulV k j))
    (m : Far s (mulV t g) (mulV k j)) : 0.2 ≤ t := by
  by_contra! hsmall
  have ht' : t ≤ 1 := by linarith
  have hc := narrow hk ht hk' ht' hj hg m.symm
  rw [dot_flip g j] at hc
  have hm := margin ht hk hg hj m
  have hl : 0.2 ≤ k := by
    have hn : 0 ≤ 2*t*k*|dot g j| := by positivity
    by_contra! hh
    nlinarith
  have hb := large_cos he hj (by linarith) hr' hl hk' i
  apply short_fail he hg hr ht hsmall _ hu h
  by_contra! hx
  have htst := gram_test he hg hj (show |dot e g| ≤ 0.78 by rwa [abs_of_nonneg ha])
    (show |dot e j| ≤ 0.542 by linarith) (show |dot g j| ≤ 0.1 by linarith)
  norm_num at htst

def cross (u v : V) := u.1*v.2 - u.2*v.1
lemma comps (e g : V) : (dot e g)^2 + (cross e g)^2 = N e * N g := by
  unfold dot cross N; ring
lemma inner (e g j : V) : dot e g*dot e j + cross e g*cross e j = N e * dot g j := by
  unfold dot cross N; ring

lemma cross_dist {e g j : V} (he : N e = 1) (hg : N g = 1) (hj : N j = 1)
    (ha : |dot e g| ≤ 0.542) (hb : |dot e j| ≤ 0.542) (hc : |dot g j| ≤ 0.5)
    (ha' : 0 ≤ dot e g) (hb' : 0 ≤ dot e j) :
    cross e g*cross e j < 0 ∧ 0.41 < |dot g j| := by
  have a := comps e g
  have b := comps e j
  have c := inner e g j
  rw [he,hg] at a
  rw [he,hj] at b
  rw [he] at c
  rw [abs_of_nonneg ha'] at ha
  rw [abs_of_nonneg hb'] at hb
  have hg' : 0.84 < |cross e g| := by nlinarith [sq_abs (cross e g),abs_nonneg (cross e g)]
  have hj' : 0.84 < |cross e j| := by nlinarith [sq_abs (cross e j),abs_nonneg (cross e j)]
  have h : 0.84*0.84 < |cross e g*cross e j| := by
    rw [abs_mul]
    gcongr
  rcases lt_abs.mp h with h|h
  · nlinarith [le_abs_self (dot g j)]
  · constructor
    · linarith
    · nlinarith [neg_le_abs (dot g j)]

end
end Plane
