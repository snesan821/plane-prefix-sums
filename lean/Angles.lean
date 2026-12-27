import Region
namespace Plane
noncomputable section

def mulV (r : ℝ) (u : V) : V := (r*u.1,r*u.2)
def Far (s : Shape) (u v : V) := ¬ Merge (K s) u v

lemma Far.symm {s : Shape} {u v : V} (h : Far s u v) : Far s v u := fun m => h (mmFlip.mp m)
lemma Far.neg {s : Shape} {u v : V} (h : Far s u v) : Far s u (-v) := fun m => h (mmNeg.mp m)
lemma Far.rotate {s : Shape} {u v : V} (h : Far s u v) : Far s (rot u) (rot v) :=
  fun m => h (mmRot.mp m)

lemma Far.gt {s : Shape} {u v : V} (h : Far s u v) : 1 < N (u-v) :=
  lt_of_not_ge (fun hd => h (Or.inr (Or.inl hd)))

lemma Far.avoid {s : Shape} {u v : V} (h : Far s u v) : s.M < Q s (u-v) :=
  lt_of_not_ge (fun hd => h (Or.inr (Or.inr (Or.inl hd))))

lemma normMul (t : ℝ) (v : V) : N (mulV t v) = t^2 * N v := by simp [N,mulV]; ring
lemma dotMul (r t : ℝ) (u v : V) : dot (mulV r u) (mulV t v) = r*t * dot u v := by
  simp [dot,mulV]; ring

lemma normalized {s : Shape} {u v : V} (hu : K s u) (h : Far s u v) :
    ∃ r : ℝ, ∃ e : V, 0 < r ∧ N e = 1 ∧ v = mulV r e := by
  have hn : 0 < N v := by
    by_contra! h1
    unfold N at h1
    have h2 : v = 0 := Prod.ext (by simp; nlinarith) (by simp; nlinarith)
    exact h (Or.inl (by simpa [h2] using hu))
  let r := Real.sqrt (N v)
  have hr : 0 < r := Real.sqrt_pos.mpr hn
  have hs : r^2 = N v := Real.sq_sqrt hn.le
  refine ⟨r,mulV r⁻¹ v,hr,?_,?_⟩
  · rw [normMul,← hs]
    field_simp
  · ext <;> simp [mulV] <;> field_simp

lemma margin {s : Shape} {r t : ℝ} {u v : V} (_hr : 0 < r) (_ht : 0 < t)
    (hu : N u = 1) (hv : N v = 1) (h : Far s (mulV r u) (mulV t v)) :
    1+2*r*t*|dot u v| < r^2+t^2 := by
  have a := h.gt
  have b : 1 < N (mulV r u+mulV t v) := lt_of_not_ge fun hd => h (Or.inl (Or.inl hd))
  rw [sq_id,normMul,normMul,dotMul,hu,hv] at a
  rw [sq_plus,normMul,normMul,dotMul,hu,hv] at b
  rcases le_total 0 (dot u v) with hp | hn
  · rw [abs_of_nonneg hp]; linarith
  · rw [abs_of_nonpos hn]; linarith

lemma narrow {s : Shape} {r t : ℝ} {u v : V}
    (hr : 0 < r) (ht : 0 < t) (hr' : r ≤ 1) (ht' : t ≤ 1)
    (hu : N u = 1) (hv : N v = 1) (h : Far s (mulV r u) (mulV t v)) :
    2*|dot u v| < t := by
  have hm := margin hr ht hu hv h
  by_contra! hx
  have ha := mul_le_mul_of_nonneg_left hx (mul_pos hr ht).le
  have hb := mul_nonneg (sub_nonneg.mpr hr')
    (show 0 ≤ 1+r-t^2 by nlinarith)
  linarith

lemma gram {e g j : V} (he : N e = 1) (hg : N g = 1) (hj : N j = 1) :
    1 ≤ |dot e g|^2 + |dot e j|^2 + |dot g j|^2 + 2*|dot e g| *|dot e j| *|dot g j| := by
  have h : N e * N g * N j + 2*dot e g*dot e j*dot g j =
      N j*(dot e g)^2 + N g*(dot e j)^2 + N e*(dot g j)^2 := by
    unfold N dot; ring
  rw [he,hg,hj] at h
  rw [sq_abs,sq_abs,sq_abs]
  have ha := neg_le_abs (dot e g * dot e j * dot g j)
  rw [abs_mul,abs_mul] at ha
  linarith

lemma gram_test {e g j : V} (he : N e = 1) (hg : N g = 1) (hj : N j = 1)
    {a b c : ℝ} (ha : |dot e g| ≤ a) (hb : |dot e j| ≤ b) (hc : |dot g j| ≤ c) :
    1 ≤ a^2 + b^2 + c^2 + 2*a*b*c := by
  refine (gram he hg hj).trans ?_
  have := (abs_nonneg _).trans ha
  have := (abs_nonneg _).trans hb
  gcongr


lemma disk_size {r : ℝ} {v : V} (hv : N v = 1) (h : disk (mulV r v)) : r ≤ 1 := by
  change N _ ≤ 1 at h
  rw [normMul,hv] at h
  nlinarith

lemma three_disk {s : Shape} {u v w : V} (hu : disk u) (hv : disk v) (hw : disk w)
    (h : Far s u v) (i : Far s u w) (j : Far s v w) : False := by
  obtain ⟨r,e,hr,he,rfl⟩ := normalized (Or.inl hv) h.symm
  obtain ⟨t,g,ht,hg,rfl⟩ := normalized (Or.inl hu) h
  obtain ⟨k,f,hk,hf,rfl⟩ := normalized (Or.inl hu) i
  have a := disk_size he hu
  have b := disk_size hg hv
  have c := disk_size hf hw
  have d := narrow hr ht a b he hg h
  have l := narrow hr hk a c he hf i
  have m := narrow ht hk b c hg hf j
  have x : |dot e g| < 1/2 := by linarith
  have y : |dot e f| ≤ 1/2 := by linarith
  have z : |dot g f| ≤ 1/2 := by linarith
  have := gram_test he hg hf (le_refl _) y z
  nlinarith [abs_nonneg (dot e g)]

def L (s : Shape) (u v : V) := u.1*v.1+s.q*u.2*v.2

lemma ellipse_diff (s : Shape) (u v : V) : Q s (u-v) = Q s u + Q s v - 2*L s u v := by
  simp [Q,L]; ring

lemma ell_cap (s : Shape) (v : V) : Q s v ≤ 4*N v := by
  unfold Q N
  nlinarith [mul_le_mul_of_nonneg_right s.hi.le (sq_nonneg v.2)]

lemma ell_lower (s : Shape) {u p : V} {r t : ℝ} (hpt : 0 ≤ r*t) (hu : N u = r^2) (hp : N p ≤ t^2) :
    L s u p ≥ dot u p - 1.5*(r*t - dot u p) := by
  have h : r^2 * N p ≤ r^2 * t^2 := by gcongr
  have hsq : (u.1*p.1-u.2*p.2)^2 ≤ r^2*t^2 := by
    apply le_trans _ h
    rw [← hu]
    unfold N
    linarith only [sq_nonneg (u.1*p.2+u.2*p.1)]
  have hdot : (dot u p)^2 ≤ r^2*t^2 := by
    apply le_trans _ h
    rw [← hu]
    unfold N
    unfold dot
    linarith only [sq_nonneg (u.1*p.2-u.2*p.1)]
  have h1 : dot u p ≤ r*t := by nlinarith
  have h2 : u.1*p.1-u.2*p.2 ≤ r*t := by nlinarith
  unfold L dot at *
  have h3 := mul_nonneg (show 0 ≤ s.q-1 by linarith [s.lo]) (sub_nonneg.mpr h2)
  have h4 := mul_nonneg (show 0 ≤ 4-s.q by linarith [s.hi]) (sub_nonneg.mpr h1)
  linarith

end
end Plane
