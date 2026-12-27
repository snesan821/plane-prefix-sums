import Tangent
namespace Plane
noncomputable section

variable (p : Params)

lemma y_est {A B : ℝ}
    (h : (p.x+A)^2+p.q*(p.z+B)^2 = p.M) :
    2*p.b*B ≤ -8*p.a*A-5*B^2 := by
  have hb := p.hb.1
  obtain ⟨_,_,hz,hz',_⟩ := bounds p
  have hq := (qbounds p).1
  have h1 := qval p
  unfold Params.M at h
  have h2 : p.q*p.z*(2*p.b*B+8*p.a*A) = -p.b*(A^2+p.q*B^2) := by
    linear_combination p.b*h + 2*A*h1
  have h3 : p.q*p.z*(2*p.b*B+8*p.a*A+5*B^2) ≤ 0 := by
    have ha : 0 ≤ p.b*A^2 := mul_nonneg (by linarith only [hb]) (sq_nonneg _)
    have hh : 0 ≤ (p.b-5*p.z)*p.q*B^2 :=
      mul_nonneg (mul_nonneg (by linarith only [hb,hz']) (by linarith only [hq])) (sq_nonneg _)
    linarith only [ha,hh,h2]
  have h4 : 0 < p.q*p.z := mul_pos (by linarith only [hq]) (by linarith only [hz])
  linarith only [nonpos_of_mul_nonpos_right h3 h4]

lemma w_est {A C : ℝ}
    (h : (p.c-A)^2+(p.d+C)^2 = 1) :
    2*p.b*C ≤ 4*p.a*A-C^2 := by
  have hb := p.hb.1
  have hd := p.hd.2
  have h1 : p.d*(2*p.b*C-4*p.a*A) = -p.b*(A^2+C^2) := by
    linear_combination p.b*h - p.b*p.v + 2*A*p.opt
  have h2 : p.d*(2*p.b*C-4*p.a*A+C^2) ≤ 0 := by
    have ha : 0 ≤ p.b*A^2 := mul_nonneg (by linarith only [hb]) (sq_nonneg _)
    have hc : 0 ≤ (p.b-p.d)*C^2 := mul_nonneg (by linarith only [hb,hd]) (sq_nonneg _)
    linarith only [ha,hc,h1]
  have h3 : 0 < p.d := by linarith only [p.hd.1]
  linarith only [nonpos_of_mul_nonpos_right h2 h3]

lemma mixed_slope {X Y : ℝ} (h : X^2 + p.q*Y^2 = p.M)
    (hx : 0.969 < X) (hy : 0 ≤ Y) (hy' : Y < 0.245) :
    |X-p.x| ≤ |Y-p.z| ∧ (X ≤ p.x → p.z ≤ Y) ∧ (p.x ≤ X → Y ≤ p.z) := by
  obtain ⟨a,_,c,d,_⟩ := bounds p
  obtain ⟨ql,qh⟩ := qbounds p
  have l : 0 < X+p.x := by linarith
  have r : 0 < p.q*(Y+p.z) :=
    mul_pos (by linarith only [ql]) (by linarith only [hy,c])
  have lt : p.q*(Y+p.z) ≤ X+p.x := by
    nlinarith only [a,hx,hy,c,d,hy',qh]
  have eq : (X+p.x)*(X-p.x) = p.q*(Y+p.z)*(p.z-Y) := by
    unfold Params.M at h
    linarith only [h]
  constructor
  · apply (mul_le_mul_iff_right₀ l).mp
    calc
      _ = p.q*(Y+p.z)*|Y-p.z| := by
        have e := congrArg abs eq
        rwa [abs_mul, abs_mul (p.q*(Y+p.z)),abs_of_pos l,abs_of_pos r,abs_sub_comm p.z Y] at e
      _ ≤ _ := mul_le_mul_of_nonneg_right lt (abs_nonneg _)
  constructor
  · intro h1
    have hh := mul_nonpos_of_nonneg_of_nonpos l.le (sub_nonpos.mpr h1)
    rw [eq] at hh
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh r)
  · intro h1
    have hh := mul_nonneg l.le (sub_nonneg.mpr h1)
    rw [eq] at hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh r)

end
end Plane
