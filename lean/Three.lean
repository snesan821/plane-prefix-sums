import Witness

/-! A second certificate. The cutoff is strict, so equality closes a branch. -/
namespace Three

def improved : List Point :=
  [(73,377,-154), (73,-377,-154), (311,200,160), (311,200,160),
   (71,378,-155), (75,-378,-153), (304,-244,142), (170,171,331),
   (170,171,331), (164,219,-312), (0,289,298), (284,-106,284),
   (0,253,329), (290,-129,267), (278,-258,168), (76,179,367),
   (255,-327,0), (-226,348,0), (280,-306,0), (-171,378,0), (342,-235,0)]

def small (p : Point) : Bool :=
  p.1.natAbs < 752 && p.2.1.natAbs < 752 && p.2.2.natAbs < 752

def survives (p : Point) : List Point → Bool
  | [] => small p
  | v :: w => small p &&
      (survives (p.1+v.1, p.2.1+v.2.1, p.2.2+v.2.2) w ||
       survives (p.1-v.1, p.2.1-v.2.1, p.2.2-v.2.2) w)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem stronger :
    improved.all (fun p => p.1^2 + p.2.1^2 + p.2.2^2 ≤ 172548) = true ∧
    survives (0,0,0) improved = false := by decide

#print axioms stronger
end Three
