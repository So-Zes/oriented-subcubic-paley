module

public import Draft.Core.GateJointCover
public import Draft.Core.GateStarPlaneRead
public import Draft.Core.GateStarPaintable

@[expose] public section

/-! # Restoring the private vertices selected by a joint biclique cover -/

namespace Seven.GateStar.Joint

theorem labels {a b c : Shape} {pa pb pc : Projection} {rs : List (List Nat)}
    (left : pa.Matches a true) (mid : pb.Matches b false) (right : pc.Matches c false)
    (checked : let m := Slice.size (a.bases true)
               let n := Slice.size (b.bases false)
               let q := Slice.size (c.bases false)
               cover (chart m n pa pb pc) (mask (m*n)) (mask q) rs = mask (m*n)) :
    AllLabels a b c := by
  intro x y z hx hy hz
  obtain ⟨h, bound, one, two, three⟩ := witness checked hx hy hz
  exact ⟨h, bound, pa.read left bound hx one, pb.read mid bound hy two, pc.read right bound hz three⟩

theorem of_claim {a b c : Shape} {pa pb pc : Projection}
    (left : pa.Matches a true) (mid : pb.Matches b false) (right : pc.Matches c false)
    (checked : let m := Slice.size (a.bases true)
               let n := Slice.size (b.bases false)
               let q := Slice.size (c.bases false)
               Claim (chart m n pa pb pc) (mask (m*n)) (mask q) (mask (m*n))) :
    AllLabels a b c := by
  obtain ⟨rs, ok⟩ := checked
  exact labels left mid right ok

end Seven.GateStar.Joint
