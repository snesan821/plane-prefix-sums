import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Plane

/-! Offsets may be arbitrary. The order and every sign are unconstrained
except that the chosen sign applies to the entire column. -/
namespace Amp

abbrev Word (ι : Type) := List (ι → ℝ)

def bounded {ι : Type} (a : ℝ) (p : ι → ℝ) : Word ι → Prop
  | [] => ∀ i, |p i| < a
  | v :: vs => (∀ i, |p i| < a) ∧ (bounded a (p+v) vs ∨ bounded a (p-v) vs)

def Forces {ι : Type} (a : ℝ) (w : Word ι) : Prop :=
  ∀ p, ¬ bounded a p w

def Hard {ι : Type} [Fintype ι] (a : ℝ) : Prop :=
  ∃ w : Word ι, (∀ v ∈ w, ∑ i, v i ^ 2 ≤ 1) ∧ Forces a w

/-- Two differently sized sources, with dimension 2 times the product. -/
def ProductClaim : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (a b : ℝ), Hard (ι := ι) a → Hard (ι := κ) b →
    Hard (ι := κ × ι × Bool) ((a+b) / Real.sqrt 2)

def PowerClaim : Prop := ∀ (k : ℕ) (a : ℝ), 0 < a → a < Real.sqrt (2^k) →
  Hard (ι := Fin (2^(2^k - 1))) a


noncomputable section
variable {ι κ : Type}
abbrev Space (ι κ : Type) := κ × ι × Bool → ℝ

def mean (p : Space ι κ) (j : κ) (i : ι) :=
  (p (j,i,true) + p (j,i,false)) / Real.sqrt 2

def track (p : Space ι κ) (f : κ → ι) (j : κ) :=
  (p (j,f j,true) - p (j,f j,false)) / Real.sqrt 2

def unit [Fintype ι] (w : Word ι) := ∀ v ∈ w, ∑ i, v i ^ 2 ≤ 1

def protectedAt (s : Finset κ) (p : Space ι κ) (a : ℝ) :=
  ∀ j ∈ s, ∃ i, a ≤ |mean p j i|

def fixed (s : Finset κ) (w : List (Space ι κ)) :=
  ∀ v ∈ w, ∀ j ∈ s, ∀ i, mean v j i = 0

lemma freeze {p v : Space ι κ} {j : κ} (hv : ∀ i, mean v j i = 0) :
    mean (p+v) j = mean p j ∧ mean (p-v) j = mean p j := by
  have hm (i : ι) := hv i
  unfold mean at *
  simp only [div_eq_mul_inv] at *
  constructor <;> funext i <;> simp only [Pi.add_apply, Pi.sub_apply] <;>
    linarith only [hm i]

lemma pass {p : Space ι κ} {s : Finset κ} {w r : List (Space ι κ)}
    {h : ℝ} (hw : fixed s w) (hb : bounded h p (w ++ r)) :
    bounded h p w ∧ ∃ q, (∀ j ∈ s, mean q j = mean p j) ∧ bounded h q r := by
  induction w generalizing p with
  | nil =>
    refine ⟨?_,p,fun _ _ => rfl,by simpa using hb⟩
    cases r <;> simp only [List.nil_append, bounded] at hb ⊢
    · exact hb
    · exact hb.1
  | cons v w ih =>
    rw [List.cons_append, bounded] at hb
    have hx : fixed s w := fun t ht => hw _ (List.mem_cons_of_mem _ ht)
    have hv (j : κ) (hj : j ∈ s) := freeze (p := p) (hw v (by simp) j hj)
    rw [bounded]
    rcases hb.2 with hp | hm
    · obtain ⟨hs,q,hq,hr⟩ := ih hx hp
      exact ⟨⟨hb.1, Or.inl hs⟩,q,fun j hj => (hq j hj).trans (hv j hj).1,hr⟩
    · obtain ⟨hs,q,hq,hr⟩ := ih hx hm
      exact ⟨⟨hb.1, Or.inr hs⟩,q,fun j hj => (hq j hj).trans (hv j hj).2,hr⟩

variable [DecidableEq ι] [DecidableEq κ]

def orig (j : κ) (v : ι → ℝ) : Space ι κ :=
  fun t => if t.1 = j then v t.2.1 / Real.sqrt 2 else 0

def det (f : κ → ι) (v : κ → ℝ) : Space ι κ :=
  fun t => if t.2.1 = f t.1 then
    (if t.2.2 then v t.1 else -v t.1) / Real.sqrt 2 else 0

lemma root : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma rootpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

omit [DecidableEq ι] in
lemma orig_energy [Fintype ι] [Fintype κ] (j : κ) (v : ι → ℝ) :
    ∑ i, orig j v i ^ 2 = ∑ i, v i ^ 2 := by
  simp [Fintype.sum_prod_type, orig, ite_pow,
    Finset.sum_ite_irrel, div_pow, two_mul, add_halves]


omit [DecidableEq κ] in
lemma det_energy [Fintype ι] [Fintype κ] (f : κ → ι) (v : κ → ℝ) :
    ∑ i, det f v i ^ 2 = ∑ i, v i ^ 2 := by
  simp [Fintype.sum_prod_type, det, ite_pow, div_pow, add_halves, ite_add_ite]



omit [DecidableEq κ] in
lemma det_fixed (f : κ → ι) (v : κ → ℝ) (j : κ) (i : ι) :
    mean (det f v) j i = 0 := by
  by_cases h : i = f j <;> simp [mean,det,h,neg_div]

lemma scale (x y z : ℝ) :
    (x+z/Real.sqrt 2-(y+ -z/Real.sqrt 2)) / Real.sqrt 2 =
    (x-y)/Real.sqrt 2 + z := by
  have := rootpos
  field_simp
  linarith only [congrArg (fun s : ℝ => z*s) root]

omit [DecidableEq κ] in
lemma det_track (f : κ → ι) (v : κ → ℝ) (p : Space ι κ) :
    track (p+det f v) f = track p f + v ∧
    track (p-det f v) f = track p f - v := by
  constructor <;> funext j <;> simp only [track, Pi.add_apply, Pi.sub_apply, det, ↓reduceIte]
  · exact scale _ _ _
  · simpa [neg_neg,neg_div, sub_eq_add_neg] using
      scale (p (j,f j,true)) (p (j,f j,false)) (-v j)

omit [DecidableEq ι] in
lemma orig_mean (j : κ) (v : ι → ℝ) (p : Space ι κ) :
    mean (p+orig j v) j = mean p j + v ∧
    mean (p-orig j v) j = mean p j - v := by
  constructor <;> funext i <;> simp only [mean, Pi.add_apply, Pi.sub_apply, orig, ↓reduceIte]
  · simpa only [neg_div, ← neg_add, sub_neg_eq_add] using
      scale (p (j,i,true)) (-p (j,i,false)) (v i)
  · have := rootpos
    field_simp
    linarith only [congrArg (fun s : ℝ => v i*s) root]

omit [DecidableEq ι] [DecidableEq κ] in
lemma see {a b : ℝ} {p : Space ι κ} {i : ι} {j : κ}
    (hp : ∀ t, |p t| < (a+b)/Real.sqrt 2) (hm : a ≤ |mean p j i|) :
    |(p (j,i,true) - p (j,i,false)) / Real.sqrt 2| < b := by
  have hu := abs_lt.mp (hp (j,i,true))
  have hv := abs_lt.mp (hp (j,i,false))
  have he : 2 * ((a+b)/Real.sqrt 2) = (a+b) * Real.sqrt 2 := by
    have := rootpos
    field_simp
    linarith only [congrArg (fun t : ℝ => (a+b)*t) root]
  rw [mean, abs_div, abs_of_pos rootpos, le_div_iff₀ rootpos] at hm
  rw [abs_div, abs_of_pos rootpos, div_lt_iff₀ rootpos, abs_lt]
  rcases le_abs.mp hm with h|h <;> constructor <;> linarith

omit [DecidableEq κ] in
lemma detect {a b : ℝ} {p : Space ι κ} {f : κ → ι} {w : Word κ}
    (hp : ∀ j, a ≤ |mean p j (f j)|)
    (hs : bounded ((a+b)/Real.sqrt 2) p (w.map (det f))) :
    bounded b (track p f) w := by
  induction w generalizing p with
  | nil => exact fun j => see hs (hp j)
  | cons v w ih =>
    rw [List.map_cons, bounded] at hs
    rw [bounded]
    refine ⟨fun j => see hs.1 (hp j),?_⟩
    have hf (j : κ) := freeze (p := p) (det_fixed f v j)
    rcases hs.2 with h|h
    · left
      rw [← (det_track f v p).1]
      exact ih (fun j => by rw [(hf j).1]; exact hp j) h
    · right
      rw [← (det_track f v p).2]
      exact ih (fun j => by rw [(hf j).2]; exact hp j) h


variable [Fintype ι] [Fintype κ]

omit [DecidableEq ι] [DecidableEq κ] in
lemma allDetectors {a b : ℝ} (hb : Hard (ι := κ) b) (F : Finset (κ → ι)) :
    ∃ w : List (Space ι κ), unit w ∧ fixed Finset.univ w ∧
      ∀ f ∈ F, ∀ p, (∀ j, a ≤ |mean p j (f j)|) →
      ¬ bounded ((a+b)/Real.sqrt 2) p w := by
  classical
  obtain ⟨y,hy,fy⟩ := hb
  induction F using Finset.induction_on with
  | empty => exact ⟨[], by simp [unit], by simp [fixed], by simp⟩
  | @insert f F _ ih =>
    obtain ⟨r,hr,fr,h⟩ := ih
    have hd : fixed Finset.univ (y.map (det f)) := by
      intro v hv j _ i
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
      exact det_fixed f t j i
    refine ⟨y.map (det f) ++ r, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with h1|h2
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h1
        rw [det_energy]
        exact hy t ht
      · exact hr _ h2
    · intro v hv
      exact (List.mem_append.mp hv).elim (hd v) (fr v)
    · intro g hg p hp hs
      obtain ⟨hdp,q,hq,hqr⟩ := pass hd hs
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact fy _ (detect hp hdp)
      · apply h _ hg q _ hqr
        intro j
        rw [hq j (Finset.mem_univ _)]
        exact hp j

def trap (ι : Type) [Fintype ι] (a b : ℝ) (s : Finset κ) :=
  ∃ w : List (Space ι κ), unit w ∧ fixed s w ∧
    ∀ p, protectedAt s p a → ¬ bounded ((a+b)/Real.sqrt 2) p w

omit [DecidableEq ι] [DecidableEq κ] in
lemma full (ι : Type) [Fintype ι] (a : ℝ) {b : ℝ} (hb : Hard (ι := κ) b) :
    trap ι a b (Finset.univ : Finset κ) := by
  classical
  obtain ⟨w,hw,fw,h⟩ := allDetectors (a := a) hb (Finset.univ : Finset (κ → ι))
  refine ⟨w,hw,fw,?_⟩
  intro p hp
  have hp' : ∀ j, ∃ i, a ≤ |mean p j i| := fun j => hp j (Finset.mem_univ j)
  exact h (Classical.choose (Classical.axiomOfChoice hp')) (Finset.mem_univ _) p
    (Classical.choose_spec (Classical.axiomOfChoice hp'))


omit [DecidableEq ι] in
lemma nest {a b : ℝ} {s : Finset κ} {j : κ} (hj : j ∉ s)
    (ht : trap ι a b (insert j s)) (y : Word ι) (hy : unit y) :
    ∃ w : List (Space ι κ), unit w ∧ fixed s w ∧
      ∀ p, protectedAt s p a → bounded ((a+b)/Real.sqrt 2) p w →
        bounded a (mean p j) y := by
  obtain ⟨t,ut,ft,nt⟩ := ht
  have small (p : Space ι κ) (hp : protectedAt s p a)
      (h : bounded ((a+b)/Real.sqrt 2) p t) : ∀ i, |mean p j i| < a := by
    intro i
    by_contra! hi
    refine nt p ?_ h
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact ⟨_,hi⟩
    · exact hp k hk
  have fs : fixed s t := fun v hv k hk => ft v hv k (Finset.mem_insert_of_mem hk)
  induction y with
  | nil => exact ⟨t,ut,fs,small⟩
  | cons v y ih =>
    obtain ⟨w,uw,fw,hw⟩ := ih (fun r hr => hy r (List.mem_cons_of_mem _ hr))
    have f (k : κ) (hk : k ∈ s) (i : ι) : mean (orig j v) k i = 0 := by
      have hx : k ≠ j := by rintro rfl; contradiction
      simp [mean, orig, hx]
    refine ⟨t ++ orig j v :: w, ?_, ?_, ?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with hu|hu
      · exact ut _ hu
      rcases List.mem_cons.mp hu with rfl|hu
      · rw [orig_energy]
        exact hy _ (by simp)
      · exact uw _ hu
    · intro u hu
      rcases List.mem_append.mp hu with hu|hu
      · exact fs _ hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact f
      · exact fw _ hu
    · intro p hp hs
      obtain ⟨htp,q,hq,hqw⟩ := pass ft hs
      have keep (k : κ) (hk : k ∈ s) := freeze (p := q) (f k hk)
      have old (k : κ) (hk : k ∈ s) := hq k (Finset.mem_insert_of_mem hk)
      rw [bounded]
      refine ⟨small p hp htp,?_⟩
      rw [← hq j (Finset.mem_insert_self _ _)]
      rw [bounded] at hqw
      rcases hqw.2 with h|h
      · left
        rw [← (orig_mean j v q).1]
        refine hw _ ?_ h
        intro k hk
        rw [(keep k hk).1, old k hk]
        exact hp k hk
      · right
        rw [← (orig_mean j v q).2]
        refine hw _ ?_ h
        intro k hk
        rw [(keep k hk).2, old k hk]
        exact hp k hk

theorem product_rule : ProductClaim := by
  classical
  intro I J _ _ _ _ a b ha hb
  have reduce (s : Finset J) : trap I a b s → Hard (ι := J × I × Bool) ((a+b)/Real.sqrt 2) := by
    induction s using Finset.induction_on with
    | empty =>
      rintro ⟨w,hw,_,fw⟩
      exact ⟨w,hw,fun p => fw p (by simp [protectedAt])⟩
    | @insert j s hj ih =>
      intro ht
      obtain ⟨y,hy,fy⟩ := ha
      obtain ⟨w,hw,fw,h⟩ := nest hj ht y hy
      exact ih ⟨w,hw,fw,fun p hp hs => fy _ (h _ hp hs)⟩
  exact reduce Finset.univ (full I a hb)

#print axioms product_rule


end
noncomputable section

def ticks (δ : ℝ) : ℕ → Word (Fin 1)
  | 0 => []
  | n+1 => (fun _ => 1) :: (fun _ => 1-δ) :: ticks δ n

lemma atZero {a : ℝ} {p : Fin 1 → ℝ} {w : Word (Fin 1)} (h : bounded a p w) :
    -a < p 0 ∧ p 0 < a := by
  cases w <;> simp only [bounded] at h
  · exact abs_lt.mp (h 0)
  · exact abs_lt.mp (h.1 0)

lemma ticks_drift (a : ℝ) (ha : a < 1) (p : Fin 1 → ℝ) (n : ℕ)
    (hs : bounded a p (ticks (1-a) n)) : n*(1-a) ≤ |p 0| := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [ticks, bounded] at hs
    have h0 := abs_lt.mp (hs.1 0)
    rw [Nat.cast_succ]
    rcases hs.2 with h|h
    · rw [bounded] at h
      have h1 := abs_lt.mp (h.1 0)
      simp only [Pi.add_apply] at h1
      rcases h.2 with bad|good
      · have := atZero bad
        simp only [Pi.add_apply] at this
        linarith
      · have he := ih _ good
        simp only [Pi.add_apply,Pi.sub_apply] at he
        rw [abs_of_neg (by linarith)] at he
        linarith [neg_le_abs (p 0)]
    · rw [bounded] at h
      have h1 := abs_lt.mp (h.1 0)
      simp only [Pi.sub_apply] at h1
      rcases h.2 with good|bad
      · have he := ih _ good
        simp only [Pi.add_apply,Pi.sub_apply] at he
        rw [abs_of_pos (by linarith)] at he
        linarith [le_abs_self (p 0)]
      · have := atZero bad
        simp only [Pi.sub_apply] at this
        linarith

lemma base (a : ℝ) (h0 : 0 < a) (ha : a < 1) : Hard (ι := Fin 1) a := by
  obtain ⟨n,hn⟩ := exists_nat_ge (a/(1-a))
  refine ⟨ticks (1-a) n, ?_, ?_⟩
  · suffices ∀ m, unit (ticks (1-a) m) from this n
    intro m
    induction m with
    | zero => simp [ticks,unit]
    | succ m ih =>
      rw [ticks]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · simp
      rcases List.mem_cons.mp hv with rfl | hv
      · simpa [abs_of_pos h0] using ha.le
      · exact ih _ hv
  · intro p hp
    have hg := (div_le_iff₀ (by linarith : 0 < 1-a)).mp hn
    have hb := abs_lt.mpr (atZero hp)
    linarith [ticks_drift a ha p n hp]


lemma rename {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (a : ℝ)
    (h : Hard (ι := I) a) : Hard (ι := J) a := by
  obtain ⟨y,uy,fy⟩ := h
  refine ⟨y.map (fun v => v ∘ e.symm), ?_, ?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact le_trans (Equiv.sum_comp e.symm (fun i => w i ^ 2)).le (uy w hw)
  · intro p hp
    apply fy (p ∘ e)
    clear fy uy
    induction y generalizing p with
    | nil => exact fun i => hp (e i)
    | cons v y ih =>
      simp only [List.map_cons, bounded] at hp ⊢
      refine ⟨fun i => hp.1 (e i),?_⟩
      rcases hp.2 with h|h
      · left
        rw [show p ∘ e + v = (p + v ∘ e.symm) ∘ e by funext; simp]
        exact ih _ h
      · right
        rw [show p ∘ e - v = (p - v ∘ e.symm) ∘ e by funext; simp]
        exact ih _ h

theorem powers : PowerClaim := by
  intro k
  induction k with
  | zero =>
    intro a ha hb
    simp at hb ⊢
    exact base a ha hb
  | succ k ih =>
    intro a ha hb
    let D := Fin (2^(2^k - 1))
    have hD : Nonempty D := ⟨⟨0, by positivity⟩⟩
    have card : Fintype.card (D × D × Bool) = 2^(2^(k+1)-1) := by
      simp only [D, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      rw [← mul_assoc, ← pow_add, ← pow_succ]
      congr 1
      rw [pow_succ]
      have : 0 < 2^k := by positivity
      omega
    have small : a/Real.sqrt 2 < Real.sqrt (2^k) := by
      rw [div_lt_iff₀ rootpos, ← Real.sqrt_mul (by positivity), ← pow_succ]
      exact hb
    have ha' : Hard (ι := D) (a/Real.sqrt 2) :=
      ih _ (div_pos ha rootpos) small
    have h := product_rule D D _ _ ha' ha'
    have e : (a/Real.sqrt 2 + a/Real.sqrt 2)/Real.sqrt 2 = a := by
      have := rootpos
      field_simp
      linarith only [root]
    rw [e] at h
    exact rename (Fintype.equivFinOfCardEq card) a h

#print axioms powers

end
end Amp
