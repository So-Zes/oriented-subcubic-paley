module

public import Draft.Core.SquareRequestKeys
public import Draft.Core.GrownWordRows0
public import Draft.Core.GrownWordRows1
public import Draft.Core.GrownWordRows2
public import Draft.Core.GrownWordRows3
public import Draft.Core.GrownCheck

@[expose] public section

/-!
# Colouring the enlarged square against any exterior word

A reversed arc fixes one of the 384 rows, including the two actual
signs at the new ports. A boundary colouring from the corresponding
word certificate extends to the original full graph.
-/

namespace Seven.GrownWord
open SquareMasks

private def entries := (entries0 ++ entries1) ++ entries2 ++ entries3

private def tag (r : Entry) : SquareRequests.Key :=
  ⟨⟨r.o,r.i,r.j⟩,r.x,r.y⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem listed : entries.map tag = SquareRequests.keys := by decide +kernel

private theorem read {r : Entry} (hr : r ∈ entries) : r.valid := by
  simp only [entries,List.mem_append,or_assoc] at hr
  rcases hr with h | h | h | h
  · exact valid0 r h
  · exact valid1 r h
  · exact valid2 r h
  · exact valid3 r h

set_option maxRecDepth 16000 in
theorem maps {G c s t o i j x y} (m : GrownSquare G c s t o i j x y) (ori : Oriented G)
    (asked : (i,j) ∈ SquareGrow.requests (strategy o)) (π : Equiv.Perm (Fin 4)) {k : Fin 7}
    (word : SquareChain.Word k (del G (SquareGrow.shore c s i j)) (t (π 0)) (t (π 1)) (t (π 2)) (t (π 3))) :
    Maps G := by
  obtain ⟨r,hr,eqO,eqI,eqJ,eqX,eqY⟩ :
      ∃ r ∈ entries, r.o=o ∧ r.i=i ∧ r.j=j ∧ r.x=x ∧ r.y=y :=
    SquareRequests.find_key entries tag listed o i j x y asked
  obtain ⟨f,map,fit⟩ := Entry.gluing (read hr) π word
  rw [eqO,eqI,eqJ,eqX,eqY] at fit
  exact m.maps ori map fit

end Seven.GrownWord
