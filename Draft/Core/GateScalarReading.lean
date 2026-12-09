module

public import Draft.Core.GateScalarReceipt
public import Draft.Core.GatePrintedStencil
public import Draft.Core.GateOrbitSupply
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Colouring a physical elementary stencil from its least-prefix receipt -/

namespace Seven.GateSheet.Scalars

open GateBits GateTable GateCore

private theorem return_kind (k : Kind) : RefereeRows.kind (mirrorKind k)=k := by
  cases k <;> rfl

private theorem read_ports (j : Nat) (cs : List Cell) :
    (spanPorts j cs).map RefereeRows.rule = portRules j cs := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs tail =>
    simp only [spanPorts,List.map_cons,RefereeRows.rule,return_kind,portRules,tail]

private theorem read_rules (l : Layout) :
    (spanRules l).map RefereeRows.rule = GateBits.rules l.direct l.cells := by
  simp only [spanRules,GateBits.rules,List.map_append,List.map_map,
    Function.comp_def,RefereeRows.rule,read_ports]

private theorem local_kinds (M : GateMirror.Stencil) :
    (localStencil M).kinds=M.kinds.map RefereeRows.kind := by
  have mode_direct (m : GateMirror.Mode) : (mode m != .direct)=(m != .direct) := by
    cases m <;> rfl
  have ports : (localStencil M).ports=M.ports.map source := by
    simp [localStencil,GateTable.Stencil.ports,GateMirror.Stencil.ports,mode_direct,
      List.map_append,List.map_map,Function.comp_def,source]
  rw [GateTable.Stencil.kinds,GateMirror.Stencil.kinds,ports,List.map_map,List.map_map]
  apply List.map_congr_left
  intro e _
  cases e with
  | tip => rfl
  | moved e =>
    cases h : M.state e <;> simp [source,localStencil,mode,
      GateTable.Stencil.kind,GateMirror.Stencil.kind,RefereeRows.kind,h]

/-- The four small physical models share the incidence, scalar, and exception
interpretation. The numerical proof for each row only mentions printed data. -/
theorem Receipt.covers {j : Tag} {w : Nat} {bad : List Nat}
    (h : Receipt GateBits.models[j.val]! w bad) :
    Covers (packedStencil j w).kinds (packedStencil j w).rules bad := by
  obtain ⟨r,ids,addresses,rfl,matchRow,reps,centres,includeWords⟩ := h
  obtain ⟨cut,more⟩ := Bool.and_eq_true_iff.1 matchRow
  obtain ⟨same,subset⟩ := Bool.and_eq_true_iff.1 more
  let m := GateBits.models[j.val]!
  let l := m.layout r.code
  have kinds : l.cells.map Cell.kind=(packedStencil j r.code).kinds := by
    rw [←packed,local_kinds]
    have converted := congrArg (List.map RefereeRows.kind) (of_decide_eq_true same)
    simpa only [List.map_map,Function.comp_def,return_kind] using converted
  have listed : ∀ e ∈ (packedStencil j r.code).rules, e ∈ GateBits.rules l.direct l.cells := by
    intro e member
    rw [packed_rules] at member
    obtain ⟨raw,onList,rfl⟩ := List.mem_map.1 member
    rw [←read_rules]
    exact List.mem_map_of_mem (f := RefereeRows.rule) (of_decide_eq_true (List.all_eq_true.1 subset raw onList))
  rw [←kinds]
  apply Covers.mono_bad (ModeRow.orbit_covers (m := m) (row := r) (ids := ids) rfl listed
    (of_decide_eq_true cut) rfl reps centres)
  exact imagesHit_mem (f := id) (addresses := addresses) includeWords

end Seven.GateSheet.Scalars
