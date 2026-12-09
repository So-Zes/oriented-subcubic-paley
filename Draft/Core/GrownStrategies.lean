module

public import Draft.Core.SquareRequestKeys
public import Draft.Core.GrownRows0
public import Draft.Core.GrownRows1
public import Draft.Core.GrownRows2
public import Draft.Core.GrownRows3

@[expose] public section

/-!
# The secondary strategies for all reversed arcs

Each of the 96 requested arcs has four direction assignments at the new
cut. Its assigned strategy has no directed-arc request and its accepted
boundary colourings extend through the six-vertex patch.
-/

namespace Seven.SquareGrow
open SquareMasks

private def allRows := rows0 ++ rows1 ++ rows2 ++ rows3

private def tag (r : Row) : SquareRequests.Key :=
  ⟨⟨r.o,r.i,r.j⟩,r.x,r.y⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem listed : allRows.map tag = SquareRequests.keys := by decide +kernel

private theorem valid_of_mem {r : Row} (mem : r ∈ allRows) : r.valid = true := by
  simp only [allRows,List.mem_append,or_assoc] at mem
  rcases mem with h | h | h | h
  · exact valid0 r h
  · exact valid1 r h
  · exact valid2 r h
  · exact valid3 r h

set_option maxRecDepth 12000 in
theorem secondary (o : Fin 256) (i j : Fin 4) (x y : Bool)
    (asked : (i,j) ∈ requests (strategy o)) :
    ∃ t : Strategy, t.Legal ∧ requests t = [] ∧
      ∀ b : Labels, t.Realizes b → Fits o i j x y b := by
  obtain ⟨r,mem,eqO,eqI,eqJ,eqX,eqY⟩ :
      ∃ r ∈ allRows, r.o=o ∧ r.i=i ∧ r.j=j ∧ r.x=x ∧ r.y=y :=
    SquareRequests.find_key allRows tag listed o i j x y asked
  have valid := valid_of_mem mem
  refine ⟨r.choice,r.legal valid,r.no_arcs valid,?_⟩
  intro b good
  simpa only [eqO,eqI,eqJ,eqX,eqY] using r.fits valid good

end Seven.SquareGrow
