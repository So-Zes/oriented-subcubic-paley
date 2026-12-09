module

public import Draft.Core.OverlapGeometry
public import Draft.Core.OverlapTable

@[expose] public section

/-! # Pentagons in a least failure cannot share an edge -/

namespace Seven.PentagonUnion
open Overlap

theorem separated {G n} (h : CoreFailure n G) (sTheorem : Stmt.ObstructionTheorem)
    (tips : ObstructionTipSquare) (girth : Girth5 G) (theta : NoTheta G) : NoSharedPentagon G :=
  separated_of_rows ThreeLimb.library (fun s t => ⟨Slots5.chosen s t,covers5 s t⟩)
    (fun s t => ⟨Slots6.chosen s t,covers6 s t⟩) h sTheorem tips girth theta

end Seven.PentagonUnion
