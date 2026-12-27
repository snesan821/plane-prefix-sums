import Region
namespace Plane
noncomputable section

def Params.x (p : Params) := p.a+p.c
def Params.z (p : Params) := p.b-p.d
def Params.h (p : Params) := p.b+p.d
def Params.q (p : Params) := p.x * p.b / (4*p.a*p.z)
def Params.M (p : Params) := p.x^2+p.q*p.z^2
variable (p : Params)

lemma bounds : 1.03687 < p.x ∧ p.x < 1.03689 ∧ 0.15790 < p.z ∧ p.z < 0.15792 ∧
    1.6835 < p.h ∧ p.h < 1.6836 := by
  have ⟨a,b⟩ := p.ha
  have ⟨c,d⟩ := p.hb
  have ⟨e,f⟩ := p.hc
  have ⟨g,h⟩ := p.hd
  unfold Params.x Params.z Params.h
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma qval : 4*p.a*p.z*p.q = p.x*p.b := by
  have ha : 0 < p.a := by linarith [p.ha.1]
  have hz : 0 < p.z := by linarith [(bounds p).2.2.1]
  unfold Params.q
  field_simp

lemma qbounds : 3.87 < p.q ∧ p.q < 3.88 := by
  obtain ⟨a,b,c,d,_⟩ := bounds p
  have ha := p.ha.1
  have hb := p.ha.2
  have hc := p.hb.1
  have hd := p.hb.2
  have ha' : 0 < p.a := by linarith
  have hz' : 0 < p.z := by linarith
  have hx' : 0 < p.x := by linarith
  have hw : 0 < 4*p.a*p.z := by positivity
  unfold Params.q
  rw [lt_div_iff₀ hw,div_lt_iff₀ hw]
  constructor
  · calc
      _ ≤ 3.87*(4*(39025/100000 : ℝ)*0.15792) := by gcongr
      _ < 1.03687*(92071/100000 : ℝ) := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 1.03689*(92072/100000 : ℝ) := by gcongr
      _ < 3.88*(4*(39024/100000 : ℝ)*0.15790) := by norm_num
      _ ≤ _ := by gcongr

lemma Mbound : p.M < 1.172 := by
  obtain ⟨a,b,c,d,_⟩ := bounds p
  obtain ⟨g,h⟩ := qbounds p
  have hz : 0 < p.z := by linarith
  have hx : 0 < p.x := by linarith
  unfold Params.M
  calc
    _ ≤ (1.03689:ℝ)^2+3.88*0.15792^2 := by gcongr
    _ < _ := by norm_num

def shape : Shape := ⟨p.q,p.M,(qbounds p).1,(qbounds p).2,Mbound p⟩

lemma diff_squares : p.h*p.z = p.c^2-p.a^2 := by
  unfold Params.h Params.z
  linarith [p.u,p.v]

lemma tangent : 4*p.a*p.c*p.q = p.x^2 + p.h^2 := by
  have hz : 0 < p.z := by linarith [(bounds p).2.2.1]
  apply mul_left_cancel₀ hz.ne'
  have hl : p.b*p.c - p.z*p.x - p.h*(p.c-p.a) = 0 := by
    unfold Params.x Params.z Params.h
    linarith [p.opt]
  have hx : p.x*(p.c-p.a) = p.c^2-p.a^2 := by unfold Params.x; ring
  linear_combination p.c * (qval p) + p.x * hl + p.h * hx - p.h * (diff_squares p)

end
end Plane
