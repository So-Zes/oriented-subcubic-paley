module

public import Draft.Core.GrownFastCheck
public import Draft.Core.SecondarySamples
public import Draft.Core.SquareMaskPhysical

@[expose] public section

/-! Reading the computed pair of new colours as a physical secondary square certificate. -/

namespace Seven.Bounded.GrowthSupport
open SquareMasks

private def choices : Array Strategy := #[
  .twoUnequal 0 3 1 2,
  .twoUnequal 0 3 1 2,
  .unequal 1 2,
  .tree 0 1 2 3 4,
  .tree 0 1 2 3 5,
  .tree 0 1 2 3 9,
  .tree 0 1 2 3 6,
  .unequal 1 3,
  .tree 0 1 2 3 10,
  .twoUnequal 0 1 2 3,
  .twoUnequal 0 1 2 3,
  .unequal 2 3,
  .tree 0 1 2 3 1,
  .tree 0 1 2 3 1,
  .tree 0 1 2 3 1,
  .tree 0 1 2 3 0,
  .tree 0 1 2 3 0,
  .tree 0 1 2 3 0,
  .unequal 0 3,
  .tree 0 1 2 3 2,
  .tree 0 1 2 3 2,
  .unequal 0 2,
  .unequal 0 1,
  .full]

def choice (g : Fin 24) := choices[g.val]?.getD .full

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem base_mask : ∀ g : Fin 24, (choice g).mask = base g := by decide +kernel

theorem usable : ∀ g : Fin 24, (choice g).Legal ∧ SquareGrow.requests (choice g)=[] := by
  decide +kernel

end Seven.Bounded.GrowthSupport

namespace Seven.SquareGrow.Samples
open Bounded

private theorem labels_eq (a b c : Fin 7) : labels a b c=![0,a,b,c] := by
  funext k
  fin_cases k <;> rfl

private theorem directed_eq : ∀ (s : Bool) (p q : Fin 7),
    GrowthSupport.directed s p q=(SquareMasks.near s p).testBit q.val := by decide +kernel

def Entry.row (e : Entry) : SquareGrow.Row :=
  ⟨e.o,e.i,e.j,e.x,e.y,GrowthSupport.choice e.group,e.witness⟩

private theorem sample_eq (e : Entry) (sq ac : Nat) (a b c : Fin 7) :
    e.row.sample sq ac a b c = e.sample sq ac a b c := by
  simp only [Entry.sample,labels_eq,directed_eq]
  rfl

theorem Entry.valid {e : Entry} (tested : e.checked=true) : e.row.valid=true := by
  unfold Entry.checked at tested
  refine e.row.certify (PrimarySquare.lookup e.o) (GrowthSupport.base e.group) ?_ ?_ ?_
  · exact beq_iff_eq.mpr (SquareValues.lookup_eq e.o).symm
  · exact beq_iff_eq.mpr (GrowthSupport.base_mask e.group)
  · have h := GrowthSupport.usable e.group
    refine Bool.and_eq_true_iff.2 ⟨decide_eq_true h.1,
      Bool.and_eq_true_iff.2 ⟨List.isEmpty_iff.2 h.2,?_⟩⟩
    exact decide_eq_true (fun a b c =>
      (sample_eq e (PrimarySquare.lookup e.o) (GrowthSupport.base e.group) a b c).trans
        (e.tested (PrimarySquare.lookup e.o) (GrowthSupport.base e.group) tested a b c))

theorem of_mem {l : List Entry} (checked : l.all Entry.checked=true) {r : SquareGrow.Row}
    (mem : r ∈ l.map Entry.row) : r.valid=true := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.1 mem
  exact Entry.valid (List.all_eq_true.1 checked e he)

theorem of_halves {left right : List Entry} (hl : left.all Entry.checked=true)
    (hr : right.all Entry.checked=true) {r : SquareGrow.Row}
    (mem : r ∈ (left++right).map Entry.row) : r.valid=true := by
  have ok : (left++right).all Entry.checked=true := by rw [List.all_append,hl,hr,Bool.true_and]
  exact of_mem ok mem

end Seven.SquareGrow.Samples
