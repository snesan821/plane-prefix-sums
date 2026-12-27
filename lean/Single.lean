import Gap
namespace Plane
noncomputable section

lemma recover {e g j : V} {r t k : ℝ} (he : N e = 1) :
    let p := mulV r e - (mulV t g + mulV k j)
    let E := (r/2-t*dot e g)+(r/2-k*dot e j)
    dot (mulV r e) p = r*E ∧ N p = E^2 + (t*cross e g+k*cross e j)^2 := by
  intro p E
  have ha : dot e p = E := by
    dsimp [p,E,dot,mulV] at *
    unfold N at he
    linear_combination r*he
  have hb : cross e p = -(t*cross e g+k*cross e j) := by
    dsimp [p,mulV,cross]
    ring
  have hc := comps e p
  rw [ha,hb,he,one_mul,neg_sq] at hc
  refine ⟨?_,hc.symm⟩
  rw [← ha]
  unfold dot mulV
  ring

lemma oriented {s : Shape} {e g j : V} {r t k : ℝ}
    (he : N e = 1) (hg : N g = 1) (hj : N j = 1)
    (hr : 1 ≤ r) (hr' : r ≤ 1.084)
    (ht : 0 < t) (hk : 0 < k) (ht' : t ≤ 1) (hk' : k ≤ 1)
    (ha : 0 ≤ dot e g) (hb : 0 ≤ dot e j) (hu : Q s (mulV r e) ≤ s.M)
    (h : Far s (mulV r e) (mulV t g)) (i : Far s (mulV r e) (mulV k j))
    (m : Far s (mulV t g) (mulV k j)) : False := by
  have hr0 : 0 < r := by linarith
  have lt1 := long_one he hg hj hr hr' ht hk hk' ha hu h i m
  have lt2 := long_one he hj hg hr hr' hk ht ht' hb hu i h m.symm
  have h1 := large_cos he hg hr0 hr' lt1 ht' h
  have h2 := large_cos he hj hr0 hr' lt2 hk' i
  have h3 := narrow ht hk ht' hk' hg hj m
  have h4 := narrow hk ht hk' ht' hj hg m.symm
  rw [dot_flip g j] at h4
  have ga : |dot e g| ≤ 0.542 := by linarith
  have gb : |dot e j| ≤ 0.542 := by linarith
  have gc : |dot g j| ≤ 0.5 := by linarith
  have gd : |dot j g| ≤ 0.5 := by rwa [dot_flip g j]
  obtain ⟨hn,hc⟩ := cross_dist he hg hj ga gb gc ha hb
  obtain ⟨a,b,c,d⟩ := proj_gap he hg hj hr hr' (by linarith) ht' ha h1 gb gc h
  obtain ⟨aa,bb,cc,dd⟩ := proj_gap he hj hg hr hr' (by linarith) hk' hb h2 ga gd i
  have hsign : t*cross e g*(k*cross e j) < 0 := by
    linarith only [mul_neg_of_pos_of_neg (mul_pos ht hk) hn]
  have hf := transverse hr hr' a b aa bb c cc d dd hsign
  let E := (r/2-t*dot e g) + (r/2-k*dot e j)
  let p := mulV r e - (mulV t g + mulV k j)
  have hd : dot (mulV r e) p = r*E := (recover he).1
  have hp : N p ≤ 1.9025 * E^2 := by
    have hh : N p = E^2 + (t*cross e g + k*cross e j)^2 := (recover he).2
    rw [hh]
    unfold E
    linarith only [hf]
  have hf' := finish_gap hr hr' (show 0 < E by unfold E; linarith only [a,aa])
    (show E ≤ 0.38 by unfold E; linarith only [b,bb])
    (by rw [normMul,he,mul_one]) hd hp hu
  apply m
  left
  simpa [p] using hf'


lemma choose_dir {s : Shape} {e v : V} {r : ℝ} (hu : K s (mulV r e))
    (hv : disk v) (h : Far s (mulV r e) v) :
    ∃ (t : ℝ) (g : V), 0 < t ∧ t ≤ 1 ∧ N g = 1 ∧ 0 ≤ dot e g ∧
      (mulV t g = v ∨ mulV t g = -v) := by
  obtain ⟨t,g,ht,hg,rfl⟩ := normalized hu h
  have a := disk_size hg hv
  rcases le_total 0 (dot e g) with h1|h1
  · exact ⟨t,g,ht,a,hg,h1,Or.inl rfl⟩
  · exact ⟨t,-g,ht,a,by rwa [negN],by simp [dot] at *; linarith,
      Or.inr (by ext <;> simp [mulV])⟩

lemma single {s : Shape} {u v w : V} (hu : Pin s u) (hv : disk v) (hw : disk w)
    (h : Far s u v) (i : Far s u w) (m : Far s v w) : False := by
  obtain ⟨r,e,hr,he,rfl⟩ := normalized (Or.inl hv) h.symm
  have hu' : K s (mulV r e) := Or.inr (Or.inl hu.2)
  have hnorm := norm_bound hu'
  have hh := hu.1
  rw [normMul,he] at hnorm hh
  obtain ⟨t,g,ht,ht',hg,ha,eg⟩ := choose_dir hu' hv h
  obtain ⟨k,j,hk,hk',hj,hb,ej⟩ := choose_dir hu' hw i
  apply oriented he hg hj (by nlinarith) (by nlinarith) ht hk ht' hk' ha hb hu.2
  · rcases eg with eg|eg <;> rw [eg]
    · exact h
    · exact h.neg
  · rcases ej with ej|ej <;> rw [ej]
    · exact i
    · exact i.neg
  · rcases eg with eg|eg <;> rcases ej with ej|ej <;> rw [eg,ej]
    · exact m
    · exact m.neg
    · exact m.symm.neg.symm
    · exact m.neg.symm.neg.symm

end
end Plane
