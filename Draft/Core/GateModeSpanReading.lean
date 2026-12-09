module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GatePrintedStencil
public import Draft.Core.GateChunkCover
public import Draft.Core.GateStrategies

@[expose] public section

/-! # Reading an unrestricted numerical span on a physical elementary cluster -/

namespace Seven.GateSheet

open GateBits GateTable GateCore

private theorem kind_mirror (k : GateTable.Kind) : RefereeRows.kind (mirrorKind k) = k := by
  cases k <;> rfl

private theorem span_ports (j : Nat) (cs : List Cell) :
    (spanPorts j cs).map RefereeRows.rule = portRules j cs := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs tail =>
    simp only [spanPorts, List.map_cons, RefereeRows.rule, kind_mirror, portRules, tail]

private theorem span_rules (l : Layout) :
    (spanRules l).map RefereeRows.rule = GateBits.rules l.direct l.cells := by
  simp only [spanRules, GateBits.rules, List.map_append, List.map_map,
    Function.comp_def, RefereeRows.rule, span_ports]

/-- A full numerical row with the correct directed incidences colours the
actual stencil for every choice of its exterior names. -/
theorem Unrestricted.named {j : Tag} {w : Nat} (h : Unrestricted GateBits.models[j.val]! w) :
    (packedStencil j w).NamedBank := by
  obtain ⟨r,rfl,matchRow,span⟩ := h
  obtain ⟨empty,rest⟩ := Bool.and_eq_true_iff.1 matchRow
  obtain ⟨cut,listed⟩ := Bool.and_eq_true_iff.1 rest
  have cover := ModeRow.span_covers (m := GateBits.models[j.val]!) (row := r) rfl
    (fun _ mem => mem) (of_decide_eq_true cut) span
  apply Stencil.NamedBank.empty
  intro O zero _
  obtain ⟨f,good⟩ := cover O zero (by simp [of_decide_eq_true empty])
  refine ⟨f,?_⟩
  intro e he
  rw [packed_rules] at he
  obtain ⟨raw,present,rfl⟩ := List.mem_map.1 he
  apply good
  rw [← span_rules]
  exact List.mem_map_of_mem (f := RefereeRows.rule) (of_decide_eq_true (List.all_eq_true.1 listed raw present))

end Seven.GateSheet
