module

public import Draft.Core.GatePackedTransfer
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Reassembling the three scalar colours of an exceptional boundary -/

namespace Seven.GateSheet

/-- Every image certified by the original physical indices occurs in the target list. -/
theorem ExceptionBlocks.member_of_window {f : Nat → Nat} (s d a : ExceptionBlocks)
    (h : ExceptionBlocks.window f s d a 0 s.size=true) {v : Nat} (member : v ∈ s.words) : f v ∈ d.words := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 member
  have inside : i<s.size := by simpa only [s.words_length] using (List.getElem?_eq_some_iff.1 hi).choose
  have same : s.read i=v := Option.some_inj.1 ((s.lookup inside).symm.trans hi)
  have cell := of_decide_eq_true (List.all_eq_true.1 h i (List.mem_range.2 inside))
  have entry : a.read i < d.size ∧ d.read (a.read i)=f (s.read i) := by simpa only [Nat.zero_add] using cell
  exact List.mem_of_getElem? ((d.lookup entry.1).trans (congrArg some (entry.2.trans (congrArg f same))))

namespace Scalars

open GateBits

private theorem located_of_mem (src dst : List Nat) (h : ∀v ∈ src,v ∈ dst) :
    located src dst (src.map dst.idxOf).toArray=true := by
  apply List.all_eq_true.2
  intro i hi
  have inside : i<src.length := List.mem_range.1 hi
  have imap : i<(src.map dst.idxOf).length := by simpa only [List.length_map] using inside
  have found := List.idxOf_lt_length_of_mem (h src[i] (List.getElem_mem inside))
  apply decide_eq_true
  rw [List.getElem!_toArray,List.getElem!_toArray,List.getElem?_toArray,
    getElem!_pos (src.map dst.idxOf) i imap,List.getElem_map,getElem!_pos src i inside,
    getElem?_pos dst _ found,List.getElem_idxOf found]

/-- The graph-facing receipt only needs each of the three named multiplier images to be available. -/
theorem receipt_of_windows {m : PrintModel} {r : ModeRow} {bad : List Nat} {ids : Array Nat}
    {pre : List GateTable.Kind} (s d a b c : ExceptionBlocks) (source : s.words=r.bad) (target : d.words=bad)
    (geometry : agrees m r=true) (index : ((m.layout r.code).cells.take r.cut).map Cell.kind=pre)
    (reps : representatives pre=ids.toList) (complete : r.Ranked m ids 0 ids.size)
    (once : ExceptionBlocks.window id s d a 0 s.size=true)
    (twice : ExceptionBlocks.window (doubleCode ((m.layout r.code).cells.map Cell.kind)) s d b 0 s.size=true)
    (four : ExceptionBlocks.window (fun w => doubleCode ((m.layout r.code).cells.map Cell.kind)
      (doubleCode ((m.layout r.code).cells.map Cell.kind) w)) s d c 0 s.size=true) : Receipt m r.code bad := by
  let f := doubleCode ((m.layout r.code).cells.map Cell.kind)
  refine ⟨r,ids,((orbit ((m.layout r.code).cells.map Cell.kind) r.bad).map bad.idxOf).toArray,
    rfl,geometry,by rw [index]; exact reps,complete,located_of_mem _ _ ?_⟩
  intro w hw
  rw [←source] at hw
  rw [←target]
  change w ∈ (s.words ++ s.words.map f) ++ s.words.map (fun v => f (f v)) at hw
  simp only [List.mem_append,List.mem_map] at hw
  rcases hw with (h | ⟨v,h,rfl⟩) | ⟨v,h,rfl⟩
  · exact s.member_of_window d a once h
  · exact s.member_of_window d b twice h
  · exact s.member_of_window d c four h

end Scalars
end Seven.GateSheet
