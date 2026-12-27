import Double
namespace Plane
noncomputable section

lemma merge_axis {s : Shape} {u v : V} (hu : Pin s u) (hv : disk v)
    (hw : |v.2| ≤ |v.1|) (h : Far s u v) : False := by
  rcases le_total 0 (u.1*v.1) with h1 | h1
  · exact near_axis hu hv hw h1 h
  · exact near_axis hu (negDisk v |>.mpr hv) (by simpa using hw)
      (by simp; exact h1) h.neg

lemma triple (s : Shape) (u v w : V) (hu : K s u) (hv : K s v) (hw : disk w) :
    Merge (K s) u v ∨ Merge (K s) u w ∨ Merge (K s) v w := by
  by_contra! hh
  obtain ⟨h,i,j⟩ : Far s u v ∧ Far s u w ∧ Far s v w := hh
  have hr := (rotDisk w).mpr hw
  rcases kind hu with a|a|a <;> rcases kind hv with b|b|b
  · exact three_disk a b hw h i j
  · exact single b a hw h.symm j i
  · exact single b ((rotDisk _).mpr a) hr h.symm.rotate j.rotate i.rotate
  · exact single a b hw h i j
  · exact parallel a b h
  · rcases le_total |w.2| |w.1| with h1|h1
    · exact merge_axis a hw h1 i
    · exact merge_axis b hr h1 j.rotate
  · exact single a ((rotDisk _).mpr b) hr h.rotate i.rotate j.rotate
  · rcases le_total |w.2| |w.1| with h1|h1
    · exact merge_axis b hw h1 j
    · exact merge_axis a hr h1 i.rotate
  · exact parallel a b h.rotate

#print axioms triple

end
end Plane
