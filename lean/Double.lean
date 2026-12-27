import Single
namespace Plane
noncomputable section

lemma parallel {s : Shape} {u v : V} (hu : Pin s u) (hv : Pin s v)
    (h : Far s u v) : False := by
  obtain ⟨_,a,b,c⟩ := pin_est hu
  obtain ⟨_,d,e,f⟩ := pin_est hv
  have hz : |u.2-v.2| < 0.490 := by
    linarith [abs_sub u.2 v.2]
  have hw : |u.2+v.2| < 0.490 := by
    linarith [abs_add_le u.2 v.2]
  have hx : (|u.1|-|v.1|)^2 < 0.114^2 := by
    nlinarith [show -0.114 < |u.1|-|v.1| by linarith,show |u.1|-|v.1| < 0.114 by linarith]
  have gt := h.gt
  have gt' : 1 < N (u+v) := lt_of_not_ge fun hd => h (Or.inl (Or.inl hd))
  simp only [N,Prod.fst_sub,Prod.fst_add,Prod.snd_sub,Prod.snd_add] at gt gt'
  rcases le_total 0 u.1 with i|i <;> rcases le_total 0 v.1 with j|j
  · rw [abs_of_nonneg i,abs_of_nonneg j] at hx
    nlinarith [sq_abs (u.2-v.2),abs_nonneg (u.2-v.2)]
  · rw [abs_of_nonneg i,abs_of_nonpos j] at hx
    nlinarith [sq_abs (u.2+v.2),abs_nonneg (u.2+v.2)]
  · rw [abs_of_nonpos i,abs_of_nonneg j] at hx
    nlinarith [sq_abs (u.2+v.2),abs_nonneg (u.2+v.2)]
  · rw [abs_of_nonpos i,abs_of_nonpos j] at hx
    nlinarith [sq_abs (u.2-v.2),abs_nonneg (u.2-v.2)]

lemma pin_limits {s : Shape} {u : V} (hu : Pin s u) :
    N u ≤ 1.4*(|u.1|-|u.2|) ∧ 2.44*(N u-1) ≤ 1.4*(|u.1|-3.88*|u.2|) := by
  obtain ⟨a,b,c,_⟩ := pin_est hu
  constructor
  · linarith only [a,c,sq_nonneg (|u.2|-0.244),sq_abs u.2,
      show 0 ≤ |u.2| from abs_nonneg _, b]
  · have h := mul_nonneg (sub_nonneg.mpr b.le)
      (show 0 ≤ 5.432-2.44*2.87*(0.245+|u.2|) by linarith)
    linarith only [a,c,h,sq_abs u.2]

lemma near_axis {s : Shape} {u v : V} (hu : Pin s u) (hv : disk v)
    (hw : |v.2| ≤ |v.1|) (hx : 0 ≤ u.1*v.1) (h : Far s u v) : False := by
  let t := Real.sqrt (N v)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = N v := Real.sq_sqrt (by unfold N; positivity)
  have ht' : t ≤ 1 := by change N v ≤ 1 at hv; nlinarith
  have he : 0.7*t ≤ |v.1| := by
    unfold N at ht2
    nlinarith [sq_abs v.1,sq_abs v.2,abs_nonneg v.1,abs_nonneg v.2]
  have ha : u.1*v.1 = |u.1| * |v.1| := by rw [← abs_mul,abs_of_nonneg hx]
  have hb : -(|u.2| * |v.1|) ≤ u.2*v.2 := by
    have := neg_le_abs (u.2*v.2)
    rw [abs_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left hw (abs_nonneg u.2)]
  obtain ⟨h1,h2⟩ := pin_limits hu
  obtain ⟨_,a,b,_⟩ := pin_est hu
  by_cases hh : N u-1 ≤ t
  · have hd : t*N u ≤ 2*dot u v := by
      unfold dot
      linarith only [ha,hb,mul_le_mul_of_nonneg_left h1 ht,
        mul_le_mul_of_nonneg_right he (show 0 ≤ |u.1|-|u.2| by linarith)]
    have hg := h.gt
    rw [sq_id] at hg
    linarith only [ht2,hg,hd,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr ht')]
  · have hc : 2.44*t^2 ≤ 2*L s u v := by
      unfold L
      have hq : 0 ≤ s.q := by linarith [s.lo]
      have h3 := mul_le_mul_of_nonneg_left hb hq
      have h4 := mul_le_mul_of_nonneg_right s.hi.le (mul_nonneg (abs_nonneg u.2) (abs_nonneg v.1))
      have h5 := mul_le_mul_of_nonneg_right he
        (show 0 ≤ |u.1|-3.88*|u.2| by linarith)
      linarith only [h3,h4,h5,ha,mul_le_mul_of_nonneg_left h2 ht,
        mul_le_mul_of_nonneg_left (le_of_not_ge hh) ht]
    have hvq : Q s v ≤ 2.44*t^2 := by
      rw [ht2]
      unfold Q N
      have hf := mul_le_mul_of_nonneg_right s.hi.le (sq_nonneg v.2)
      nlinarith [sq_abs v.1,sq_abs v.2,abs_nonneg v.1,abs_nonneg v.2]
    have bad := h.avoid
    rw [ellipse_diff] at bad
    linarith [hu.2]

end
end Plane
