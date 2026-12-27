import Tangent
namespace Plane
noncomputable section

variable (p : Params)

lemma exact_disk {s U V' : ℝ} (h1 : U^2+((p.h+s)/2)^2 = 1)
    (h2 : V'^2+((p.h-s)/2)^2 = 1) (hs : |s| ≤ 0.32) :
    (U+V')^2+p.q*s^2 ≤ p.M := by
  let E := s^2-p.z^2
  have sum : U^2+V'^2 = p.a^2+p.c^2-E/2 := by
    unfold E Params.h Params.z at *
    linarith only [h1,h2,p.u,p.v]
  have dif : V'^2-U^2 = p.h*s := by linarith only [h1,h2]
  have hh : (V'^2-U^2)^2 = (p.c^2-p.a^2)^2 + p.h^2*E := by
    rw [dif,← diff_squares]
    unfold E
    ring
  have hq := tangent p
  unfold Params.x at hq
  let R := 2*p.a*p.c - (p.q-1/2)*E
  have hid : R^2 - (2*U*V')^2 = p.q*(p.q-1)*E^2 := by
    have aux : (2*U*V')^2 =
        (p.a^2+p.c^2-E/2)^2 - ((p.c^2-p.a^2)^2+p.h^2*E) := by
      rw [← sum,← hh]
      ring
    rw [aux]
    unfold R
    linear_combination -E * hq
  have hr : 0 ≤ R := by
    have he : E ≤ 0.32^2 := by
      unfold E
      nlinarith only [sq_abs s,abs_nonneg s,hs,sq_nonneg p.z]
    obtain ⟨a,b⟩ := qbounds p
    have hlow : 0.39*0.64 ≤ p.a*p.c := by
      have ha : 0.39 ≤ p.a := by linarith only [p.ha.1]
      have hc : 0.64 ≤ p.c := by linarith only [p.hc.1]
      gcongr
    unfold R
    linarith only [he,a,b,hlow,mul_le_mul_of_nonneg_left he (show 0 ≤ p.q-1/2 by linarith only [a])]
  have hRv : 2*U*V' ≤ R := by
    have a := (qbounds p).1
    have b : 0 ≤ p.q*(p.q-1)*E^2 := by
      have : 0 ≤ p.q-1 := by linarith only [a]
      have : 0 ≤ p.q := by linarith only [a]
      positivity
    exact le_trans (le_abs_self _) ((sq_le_sq₀ (abs_nonneg _) hr).mp (by rw [sq_abs]; linarith only [hid,b]))
  unfold R E at hRv
  unfold E at sum
  unfold Params.M Params.x
  linarith only [sum,hRv]

lemma disks_pos {u v : V} (hu : disk u) (hv : disk v)
    (h : p.h ≤ u.1 + v.1) : K (shape p) (u-v) := by
  have hb := (bounds p).2.2.2.2.1
  unfold disk at hu hv
  have a : u.1 ≤ 1 := by nlinarith
  have b : v.1 ≤ 1 := by nlinarith
  let s := u.1-v.1
  have hs : |s| ≤ 0.32 := by unfold s; rw [abs_le]; constructor <;> linarith
  let R := 1-((p.h+s)/2)^2
  let T := 1-((p.h-s)/2)^2
  have h1 : u.2^2 ≤ R := by
    have hx : (p.h+s)/2 ≤ u.1 := by unfold s; linarith
    have hy : 0 ≤ (p.h+s)/2 := by linarith [(abs_le.mp hs).1]
    unfold R
    nlinarith
  have h2 : v.2^2 ≤ T := by
    have hx : (p.h-s)/2 ≤ v.1 := by unfold s; linarith
    have hy : 0 ≤ (p.h-s)/2 := by linarith [(abs_le.mp hs).2]
    unfold T
    nlinarith
  have hr := Real.sq_sqrt ((sq_nonneg _).trans h1)
  have ht := Real.sq_sqrt ((sq_nonneg _).trans h2)
  have ar : |u.2| ≤ Real.sqrt R := by nlinarith [sq_abs u.2, Real.sqrt_nonneg R]
  have at' : |v.2| ≤ Real.sqrt T := by nlinarith [sq_abs v.2, Real.sqrt_nonneg T]
  have goal := exact_disk p (U := Real.sqrt R) (V' := Real.sqrt T)
    (by rw [hr]; unfold R; ring) (by rw [ht]; unfold T; ring) hs
  right; right
  change (u.2-v.2)^2+p.q*s^2 ≤ p.M
  have hh := abs_sub u.2 v.2
  nlinarith only [ar,at',goal,hh,abs_nonneg (u.2-v.2),sq_abs (u.2-v.2)]

end
end Plane
