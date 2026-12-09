module

public import Draft.Core.IndexedGap

@[expose] public section

/-! # The three open-arm rows when one shorter run has closed -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel
local notation "R" => reduction T ctx d clean hK oH dH same
local notation "bond" => RouteIndex.bond G v

theorem retained_after_short [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] (ok : (R).Admissible ps) {a j k : ℕ} (positive : 0 < j) (sep : j < k) (bound : k ≤ sel.extent)
    {m : LegMove} (run : m ∈ C.openRuns) (frame : RunView G C.conditions V C.openVariables (v 0) (v j) m)
    (opened : a ∈ C.openVariables) (other : a ∉ m.arms) (start : Nb G a (v 0))
    (regular : ∀ i, 0 < i → i < k → i≠j → OrdinaryAt (T:=T) C i)
    (marked : j+1<k → ∀ z, Interior G V (v (k-1)) z → z ∈ C.arms)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) (Y : ColourChange) (f : ℕ → Colour)
    (req : QMap C.conditions f) (straight : Y.sign (dir G a (v 0))=true) :
    let W := Y.word (C.word (zone sel) ctx.oriented xs last)
    ∃ U, OneOpen.Covered (Y.sign (bond (k-1))) false U ∧
      W.IndexedDraw (Y.labels ∘ f) m.arms (Y.graph (chainLinks m)) k a U := by
  obtain ⟨U,state,outgoing,draw⟩ := keep_leaf_arm T ctx d clean hK oH dH same C ok positive (by omega) run frame
    opened other start (fun i lo hi => regular i lo (by omega) (by omega)) order Y f req straight
  apply indexed_gap_clear T ctx d clean hK oH dH same C ok order Y f req (i:=j+1) (j:=k) (by omega) (by omega) bound
    (fun z h => C.unconverted T (mem_filter.1 run).1 (mem_filter.1 run).2.1 (mem_filter.1 run).2.2 h)
    (U:=U) (by simpa only [Nat.add_sub_cancel,outgoing] using state) draw
    (fun i lo hi => regular i (by omega) hi (by omega)) marked

end Seven.LegCut
