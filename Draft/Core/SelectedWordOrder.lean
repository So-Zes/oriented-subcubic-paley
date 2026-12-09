module

public import Draft.Core.LegCutRoute
public import Draft.Core.LegPositions
public import Draft.Core.OpenExtraction

@[expose] public section

/-! # Positions in the actual signed path word

A full path, a prefix, and a reversed suffix use the same normalized
indices as their pins. The i-th bond in the physical word therefore
joins positions i and i+1 in the graph.
-/

namespace Seven.RunIndex.Selection

variable {ι : Type*} {P : RunIndex ι} (sel : P.Selection)

def extent : ℕ := match sel with
  | .full _ => P.length
  | .left e _ => P.hi e
  | .right e _ => P.length-P.lo e

theorem extent_le : sel.extent≤P.length := by
  cases sel with
  | full => exact le_rfl
  | left e s => exact P.bound e s.member
  | right => exact Nat.sub_le ..

theorem rank_le_extent {i : ℕ} (bound : i≤P.length) (del : sel.deleteSite i) : sel.rank i ≤ sel.extent := by
  cases sel with
  | full => exact bound
  | left => exact del
  | right e h => exact Nat.sub_le_sub_left (show P.lo e ≤ i from del) _

end Seven.RunIndex.Selection

namespace Seven.LegCut

open Finset

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} (sel : (legs.runIndex girth).Selection)
local notation "N" => u :: (mid ++ [w])
local notation "I" => legs.runIndex girth

theorem nodes_length : (nodes sel).length=sel.extent+1 := by
  have length : (N).length=(I).length+1 := by change _=(mid.length+1)+1; simp
  cases sel with
  | full => exact length
  | left e s =>
    have bound := (I).bound e s.member
    simp only [nodes,List.length_take,length,RunIndex.Selection.extent,min_eq_left (by omega : (I).hi e+1≤(I).length+1)]
  | right e s =>
    have bound := ((I).ordered e s.member).le.trans ((I).bound e s.member)
    simp only [nodes,List.length_reverse,List.length_drop,length,RunIndex.Selection.extent]
    omega

theorem entry_eq (i : ℕ) (hi : i ≤ sel.extent) : (nodes sel)[i]'(by rw [nodes_length]; omega)=atIndex sel i := by
  have length : (N).length=(I).length+1 := by change _=(mid.length+1)+1; simp
  have bound := hi.trans sel.extent_le
  cases sel with
  | full s =>
    change (N)[i]=routeEntry N i
    exact (getElem!_pos (N) i (by omega : i<(N).length)).symm
  | left e s =>
    simp only [nodes,List.getElem_take,atIndex,RunIndex.Selection.rank]
    exact (getElem!_pos (N) i (by omega : i<(N).length)).symm
  | right e s =>
    change i≤(I).length-(I).lo e at hi
    have cutoff := ((I).ordered e s.member).le.trans ((I).bound e s.member)
    simp only [nodes,List.getElem_reverse,List.getElem_drop,atIndex,RunIndex.Selection.rank]
    rw [routeEntry,getElem!_pos (N) ((I).length-i) (by omega : (I).length-i<(N).length)]
    congr 1
    simp only [List.length_drop,length]
    omega

theorem idx_in_word (ctx : TreeContext G K) {v : ℕ} (hv : v ∈ sites sel) :
    (nodes sel).idxOf v=pos sel v := by
  obtain ⟨inside,del⟩ := (mem_sites sel _).1 hv
  have bound := List.idxOf_lt_length_of_mem inside
  have raw : (N).idxOf v ≤ (I).length := by change _ ≤ mid.length+1; simp at bound; omega
  have use := sel.rank_le_extent raw del
  change pos sel v ≤ sel.extent at use
  have atV := (entry_eq sel (pos sel v) use).trans (pos_spec sel inside).2
  calc
    (nodes sel).idxOf v = (nodes sel).idxOf ((nodes sel)[pos sel v]'(by rw [nodes_length]; omega)) :=
      congrArg (nodes sel).idxOf atV.symm
    _ = pos sel v := (node_route sel ctx).distinct.idxOf_getElem ..

theorem ordered_nodes (ctx : TreeContext G K) :
    ∃ xs last, xs++[last]=nodes sel ∧ xs.length=sel.extent ∧ TreeRoute G K (xs++[last]) ∧
      (xs++[last]).toFinset=sites sel := by
  let n := nodes sel
  let last := n.getLast (nodes_ne_nil sel)
  have split : n.dropLast++[last]=n := List.dropLast_append_getLast (nodes_ne_nil sel)
  refine ⟨_,_,split,?_,split.symm ▸ node_route sel ctx,split.symm ▸ nodes_sites sel⟩
  have len := congrArg List.length split
  simp only [List.length_append,List.length_singleton] at len
  have size := nodes_length sel
  change n.length=sel.extent+1 at size
  omega

end Seven.LegCut

namespace Seven.PathWord

theorem signed_length (G : ArcPin.ArcSet) (last : ℕ) (xs : List ℕ) : (signedPath G last xs).length=xs.length := by
  simpa only [List.length_map] using congrArg List.length (signed_names G last xs)

theorem signed_entry (G : ArcPin.ArcSet) (last : ℕ) {xs : List ℕ} {i : ℕ} (hi : i<xs.length) :
    (signedPath G last xs)[i]'(by rw [signed_length]; exact hi) =
      (xs[i],dir G xs[i] ((xs++[last])[i+1]'(by simp; omega))) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => cases xs <;> rfl
    | succ j =>
      have hj : j<xs.length := Nat.lt_of_succ_lt_succ hi
      exact ih hj

end Seven.PathWord
