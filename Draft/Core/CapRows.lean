module

public import Draft.Core.GammaPins

@[expose] public section

/-! # Identifying the finite row of a tight cap

A run in the numbered row has a distinct physical move. If the row
contains no run, the three-element lower bound applies to its actual
spokes. The tight bound then identifies the counted marks and every
run exactly.
-/

namespace Seven

open Finset

variable {G E C : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}

namespace CapFrame

def rowRuns (long : Bool) (w : Fin 6 → Fin 3) : Finset (Fin 6) :=
  univ.filter fun i => (i≠5 ∨ long=true) ∧ (w i).val=2

def rowCount (long : Bool) (w : Fin 6 → Fin 3) : ℕ :=
  Theta.counted long (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)

theorem run_receipts (T : CapFrame E) (sub : E ⊆ F.graph) (o : Oriented G) (legal : Oriented F.graph) :
    (rowRuns T.long (T.cost o legal)).card ≤ (F.runOn E).card := by
  apply T.count_moves (fun _ hi => (mem_filter.1 hi).2.1)
  intro i hi
  obtain ⟨active,width⟩ := (mem_filter.1 hi).2
  obtain ⟨m,hm,key,paired⟩ := T.positive_move o legal sub active (by omega)
  have inside := MoveFamily.key_on hm sub legal (T.edge_present i active) key
  exact ⟨m,mem_filter.2 ⟨hm,inside,paired.1 width⟩,key⟩

private theorem zero_of_rows {w : Fin 6 → Fin 3} {long : Bool} (zero : (rowRuns long w).card=0) :
    Theta.noRun long (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) := by
  have eq := card_eq_zero.1 zero
  have low (i : Fin 6) (active : i≠5 ∨ long=true) : (w i).val<2 := by
    have bound := (w i).isLt
    by_contra! fail
    have mem : i ∈ rowRuns long w := mem_filter.2 ⟨mem_univ _,active,by omega⟩
    exact notMem_empty i (eq ▸ mem)
  exact ⟨low 0 (Or.inl (by decide)),low 1 (Or.inl (by decide)),low 2 (Or.inl (by decide)),
    low 3 (Or.inl (by decide)),low 4 (Or.inl (by decide)),fun yes => low _ (Or.inr yes)⟩

theorem tight_row (T : CapFrame E) (sub : E ⊆ C) (shore : C ⊆ F.graph)
    (o : Oriented G) (d : Subcubic C) (legal : Oriented F.graph) (girth : Girth5 G)
    (sep : NoSharedPentagon G) (open' : T.Exposed C) (keep : LegMove → Bool)
    (test : F.PinTest keep C E) (one : (F.runOn E).card≤1)
    (tight : (F.effectiveOn keep C E).card + (F.runOn E).card=3) :
    let w := T.cost o legal
    (rowRuns T.long w).card=(F.runOn E).card ∧ rowCount T.long w+(rowRuns T.long w).card=3 := by
  let w := T.cost o legal
  have lower := T.cost_lower (sub.trans shore) o legal girth sep
  have upper := T.charges o legal keep sub shore d open' test
  change (T.keys o legal).card≤_ at upper
  change (univ.filter (fun i : Fin 6 => Theta.countedAt T.long w i)).card≤_ at upper
  rw [Theta.count_function] at upper
  have run := T.run_receipts (sub.trans shore) o legal
  change (rowRuns T.long w).card≤_ at run
  change (rowRuns T.long w).card = (F.runOn E).card ∧
    rowCount T.long w + (rowRuns T.long w).card = 3
  change 2 ≤ rowCount T.long w ∧ _ at lower
  change rowCount T.long w≤_ at upper
  by_cases none : (rowRuns T.long w).card=0
  · have high : 3 ≤ rowCount T.long w := lower.2 (zero_of_rows none)
    omega
  · omega

end CapFrame
end Seven
