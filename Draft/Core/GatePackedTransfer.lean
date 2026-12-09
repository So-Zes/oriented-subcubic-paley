module

public import Draft.Core.GatePackedExceptions
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Checking a signed transfer by reading its source, destination and index blocks -/

namespace Seven.GateSheet.ExceptionBlocks

def window (f : Nat → Nat) (s d a : ExceptionBlocks) (start count : Nat) : Bool :=
  (List.range count).all fun k =>
    let i := start+k
    let j := a.read i
    decide (j < d.size ∧ d.read j=f (s.read i))

theorem window_join {f : Nat → Nat} {s d a : ExceptionBlocks} {start n m : Nat}
    (first : window f s d a start n=true) (second : window f s d a (start+n) m=true) :
    window f s d a start (n+m)=true := by
  unfold window at first second ⊢
  rw [List.range_add,List.all_append,Bool.and_eq_true_iff]
  refine ⟨first,?_⟩
  simpa only [List.all_map,Function.comp_def,Nat.add_assoc] using second

/-- All three arrays keep their original physical indices. The mapped form also covers an incoming reversed row. -/
theorem images_mapped {f g : Nat → Nat} (s d a : ExceptionBlocks) (capacity : s.size ≤ a.size)
    (h : window (fun x => f (g x)) s d a 0 s.size=true) :
    Transfer.imagesAt f (s.words.map g) d.words a.words.toArray=true := by
  apply List.all_eq_true.2
  intro i hi
  have inside : i<s.size := by simpa only [List.length_map,words_length] using List.mem_range.1 hi
  have cell := of_decide_eq_true (List.all_eq_true.1 h i (List.mem_range.2 inside))
  have use : a.read i < d.size ∧ d.read (a.read i)=f (g (s.read i)) := by simpa only [Nat.zero_add] using cell
  have old : (s.words.map g)[i]! = g (s.read i) := List.getElem!_of_getElem? (by rw [List.getElem?_map,s.lookup inside]; rfl)
  have address := List.getElem!_of_getElem? (a.lookup (Nat.lt_of_lt_of_le inside capacity))
  apply decide_eq_true
  rw [List.getElem!_toArray,List.getElem!_toArray,List.getElem?_toArray,old,address,d.lookup use.1,use.2]

theorem images {f : Nat → Nat} (s d a : ExceptionBlocks) (capacity : s.size ≤ a.size)
    (h : window f s d a 0 s.size=true) : Transfer.imagesAt f s.words d.words a.words.toArray=true := by
  simpa only [List.map_id_fun',id_eq] using images_mapped (f:=f) (g:=fun x => x) s d a capacity h

end Seven.GateSheet.ExceptionBlocks
