module

public import Draft.Core.GrowthCoverGeometry
public import Draft.Core.GrowthCoverMasks
public import Draft.Core.SquareRequestKeys
public import Draft.Core.GrowthColours0
public import Draft.Core.GrowthColours1
public import Draft.Core.GrowthColours2
public import Draft.Core.GrowthColours3
public import Draft.Core.GrowthColours4
public import Draft.Core.GrowthColours5
public import Draft.Core.GrowthColours6
public import Draft.Core.GrowthColours7
public import Draft.Core.GrownRows0
public import Draft.Core.GrownRows1
public import Draft.Core.GrownRows2
public import Draft.Core.GrownRows3

@[expose] public section

/-! The secondary strategy together with its explicit extra colours covers every bounded exterior palette. -/

namespace Seven.Bounded.GrowthSupport
open SquareMasks

private def supplements := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7

private def drawings := SquareGrow.rows0 ++ SquareGrow.rows1 ++ SquareGrow.rows2 ++ SquareGrow.rows3

private def key (r : Row) : SquareRequests.Key := ⟨⟨r.o,r.i,r.j⟩,r.x,r.y⟩

private def drawingKey (r : SquareGrow.Row) : SquareRequests.Key := ⟨⟨r.o,r.i,r.j⟩,r.x,r.y⟩

private def tagged (r : Row) := (key r,choice r.group)

private def original (r : SquareGrow.Row) := (drawingKey r,r.choice)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem listed : supplements.map key = SquareRequests.keys := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem agreement : supplements.map tagged = drawings.map original := by decide +kernel

private theorem valid_of_mem {r : Row} (mem : r ∈ supplements) : r.checked=true := by
  simp only [supplements,List.mem_append,or_assoc] at mem
  rcases mem with h | h | h | h | h | h | h | h
  · exact List.all_eq_true.1 checked0 r h
  · exact List.all_eq_true.1 checked1 r h
  · exact List.all_eq_true.1 checked2 r h
  · exact List.all_eq_true.1 checked3 r h
  · exact List.all_eq_true.1 checked4 r h
  · exact List.all_eq_true.1 checked5 r h
  · exact List.all_eq_true.1 checked6 r h
  · exact List.all_eq_true.1 checked7 r h

private theorem drawing_of_mem {r : SquareGrow.Row} (mem : r ∈ drawings) : r.valid=true := by
  simp only [drawings,List.mem_append,or_assoc] at mem
  rcases mem with h | h | h | h
  · exact SquareGrow.valid0 r h
  · exact SquareGrow.valid1 r h
  · exact SquareGrow.valid2 r h
  · exact SquareGrow.valid3 r h


private theorem read {r : Row} (mem : r ∈ supplements) {b : Labels}
    (hit : (cover r.group).testBit (number b)=true) : SquareGrow.Fits r.o r.i r.j r.x r.y b := by
  have found : tagged r ∈ drawings.map original := by
    rw [← agreement]
    exact List.mem_map_of_mem mem
  obtain ⟨a,ha,same⟩ := List.mem_map.1 found
  have eq := congrArg Prod.fst same
  have eo := congrArg (fun k : SquareRequests.Key => k.site.o) eq
  have ei := congrArg (fun k : SquareRequests.Key => k.site.i) eq
  have ej := congrArg (fun k : SquareRequests.Key => k.site.j) eq
  have ex := congrArg SquareRequests.Key.x eq
  have ey := congrArg SquareRequests.Key.y eq
  have ec : a.choice=choice r.group := congrArg Prod.snd same
  change a.o=r.o at eo
  change a.i=r.i at ei
  change a.j=r.j at ej
  change a.x=r.x at ex
  change a.y=r.y at ey
  refine r.accepted (valid_of_mem mem) (choice r.group) (base_mask r.group) ?_ hit
  intro c good
  have fit := a.fits (drawing_of_mem ha) (ec.symm ▸ good)
  simpa only [eo,ei,ej,ex,ey] using fit

end Seven.Bounded.GrowthSupport

namespace Seven.Bounded
open SquareMasks GrowthSupport

set_option maxRecDepth 16000 in
theorem Menu.enlarged (m : Menu) (k : Fin 24) (o : Fin 256) (i j : Fin 4) (x y : Bool)
    (asked : (i,j) ∈ SquareGrow.requests (strategy o)) :
    ∃ v ∈ m.data.1, SquareGrow.Fits o i j x y (reindex k v) := by
  obtain ⟨r,mem,eo,ei,ej,ex,ey⟩ :
      ∃ r ∈ supplements, r.o=o ∧ r.i=i ∧ r.j=j ∧ r.x=x ∧ r.y=y :=
    SquareRequests.find_key supplements key listed o i j x y asked
  obtain ⟨v,hv,hit⟩ := Menu.growth_meets (meet r.group m k)
  exact ⟨v,hv,by simpa only [eo,ei,ej,ex,ey] using read mem hit⟩

end Seven.Bounded
