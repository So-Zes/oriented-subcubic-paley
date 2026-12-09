module

public import Draft.Core.GateBudgetData
public import Draft.Core.GatePackedIndex

@[expose] public section

/-! # The two multisets counted by the physical and bit-sliced gate budgets -/

namespace Seven.GateCore

open GateTable GateModeBits PairTable

private theorem counted {V : Type*} (xs : List V) (f : ℕ → ℕ) (g : V → Bool) (w : ℕ)
    (matchAt : ∀ i (hi : i < xs.length), (f i).testBit w=g xs[i]) :
    ((List.range xs.length).map f).countP (fun u => u.testBit w)=xs.countP g := by
  have eq : (List.range xs.length).map (fun i => (f i).testBit w)=xs.map g := by
    apply List.ext_getElem (by simp)
    intro i h _
    have hi : i < xs.length := by simpa using h
    simpa only [List.getElem_map,List.getElem_range] using matchAt i hi
  have read := congrArg (List.countP (fun t : Bool => t)) eq
  simpa only [List.countP_map,Function.comp_def] using read

def FlagNames (j : Tag) (mark run : ℕ) : Prop :=
  ∀ i : Fin (arcs j).length, mark.testBit i=useful j false (arcs j)[i.val] ∧
    run.testBit i=useful j true (arcs j)[i.val]

instance (j : Tag) (mark run : ℕ) : Decidable (FlagNames j mark run) := by
  unfold FlagNames
  infer_instance

private theorem run_count (j : Tag) (s : Edge → Mode) (mark run : ℕ) :
    ((flags (arcs j).length mark run).1.countP (fun t => t.testBit (word (trits j s))))=(runKeys j s).card := by
  rw [runKeys,(printed_distinct j).card_eq_countP]
  apply counted
  intro i hi
  rw [trit_axis j s i hi]
  cases s (arcs j)[i] <;> rfl

private theorem good_count (j : Tag) (s : Edge → Mode) (mark run : ℕ) (tags : FlagNames j mark run) :
    ((flags (arcs j).length mark run).2.countP (fun t => t.testBit (word (trits j s))))=(goodKeys j s).card := by
  rw [goodKeys,(printed_distinct j).card_eq_countP]
  apply counted
  intro i hi
  have ⟨markAt,runAt⟩ := tags ⟨i,hi⟩
  change mark.testBit i=useful j false (arcs j)[i] at markAt
  change run.testBit i=useful j true (arcs j)[i] at runAt
  cases side : s (arcs j)[i] <;> cases hm : mark.testBit i <;> cases hr : run.testBit i <;>
    simp [hm,hr,Nat.testBit_or,trit_axis j s i hi,side,goodFlag,symbol,←markAt,←runAt]

theorem budget_bit {j : Tag} {s : Edge → Mode} {mark run : ℕ} (tags : FlagNames j mark run) (ok : RowBudget j s) :
    (budget (arcs j).length mark run).testBit (word (trits j s))=true := by
  apply budget_live
  · simpa only [trits,List.length_map] using in_universe (xs:=trits j s) trits_small
  · rw [run_count j s mark run,good_count j s mark run tags]
    exact ok

end Seven.GateCore
