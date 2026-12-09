module

public import Draft.Core.GatePublishedFull
public import Draft.Core.GatePrintedStencil
public import Draft.Core.GateMirrorBank

@[expose] public section

/-! # Reading a published full gate on arbitrary physical vertex names -/

namespace Seven.GateSheet

open GateTable GateCore

private theorem slot_order (M : GateMirror.Stencil) :
    (localStencil M).ports = M.ports.map source := by
  have direct (s : GateMirror.Mode) : (mode s != .direct) = (s != .direct) := by
    cases s <;> rfl
  simp [localStencil, GateTable.Stencil.ports, GateMirror.Stencil.ports, direct,
    List.map_append, List.map_map, Function.comp_def, source]

private theorem slot_kind (M : GateMirror.Stencil) (p : GateMirror.Source) :
    (localStencil M).kind (source p) = RefereeRows.kind (M.kind p) := by
  cases p with
  | tip _ => rfl
  | moved e =>
    cases h : M.state e <;> simp [localStencil, source, GateTable.Stencil.kind,
      GateMirror.Stencil.kind, RefereeRows.kind, mode, h]

theorem packed_kinds (j : Tag) (w : Nat) :
    (packedStencil j w).kinds = (stencil GateBits.models[j.val]! w).kinds.map RefereeRows.kind := by
  rw [← packed j w]
  unfold GateTable.Stencil.kinds GateMirror.Stencil.kinds
  rw [slot_order, List.map_map, List.map_map]
  exact List.map_congr_left fun p _ => slot_kind _ p

/-- The same finite witnesses supply both a physical row and the cover
needed when the exterior names of this row are permuted. -/
theorem PublishedFull.read {j : Tag} {w : Nat}
    (h : PublishedFull (stencil GateBits.models[j.val]! w)) :
    (packedStencil j w).RowBank ∧ Covers (packedStencil j w).kinds (packedStencil j w).rules [] := by
  obtain ⟨words, checked⟩ := h
  exact RefereeRows.full_and_cover (P := packedStencil j w)
    (M := stencil GateBits.models[j.val]! w) (words := words) (packed_kinds j w) (packed_rules j w) checked

end Seven.GateSheet
