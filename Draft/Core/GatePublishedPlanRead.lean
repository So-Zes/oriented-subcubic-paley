module

public import Draft.Core.GatePublishedPlan
public import Draft.Core.GatePublishedFullRead

@[expose] public section

/-! # Reading every requested pair in the subdivided physical gate -/

namespace Seven.GateSheet.Published

open GateTable GateCore

private theorem contact_eq (M : GateMirror.Stencil) (p : GateMirror.Port) :
    (RefereeRows.port p).neighbour (localStencil M) = contact M p := by
  have direct (s : GateMirror.Mode) : (mode s != .direct) = (s != .direct) := by
    cases s <;> rfl
  have ports : (localStencil M).ports = M.ports.map source := by
    simp [localStencil, GateTable.Stencil.ports, GateMirror.Stencil.ports, direct,
      List.map_append, List.map_map, Function.comp_def, source]
  have fetch (i : Nat) : (localStencil M).ports.getD i (.tip 0) =
      source (M.ports.getD i (.tip 0)) := by
    rw [ports]
    exact List.getD_map (n := i) (l := M.ports) (d := .tip 0) source
  cases p with
  | first i =>
    simp only [RefereeRows.port, Port.neighbour, Port.slot, contact, GateMirror.Port.slot, fetch]
    cases M.ports.getD i (.tip 0) <;> rfl
  | last i =>
    simp only [RefereeRows.port, Port.neighbour, Port.slot, contact, GateMirror.Port.slot, fetch]
    cases M.ports.getD i (.tip 0) <;> rfl

private theorem proper_of_printed {M : GateMirror.Stencil} {ks : List Kind}
    (kinds : ks = M.kinds.map RefereeRows.kind) {p : GateMirror.Port} (h : proper M.kinds p = true) :
    RefereeRows.proper ks (RefereeRows.port p) = true := by
  subst ks
  cases p with
  | first i => simpa [proper, RefereeRows.proper, RefereeRows.port] using h
  | last i =>
    have eq : M.kinds[i]? = some .run := beq_iff_eq.1 h
    simp [RefereeRows.proper, RefereeRows.port, List.getElem?_map, eq, RefereeRows.kind]

private theorem mem_links {m : GateMirror.Mode} {e : Nat × Nat} {x y : Site} :
    (x,y) ∈ links m e → (x,y) ∈ GateTable.links (mode m) e := by
  cases m <;> simp [links, GateTable.links, mode]

private theorem available_local {M : GateMirror.Stencil} {entry : Request}
    (kinds : (localStencil M).kinds = M.kinds.map RefereeRows.kind) (h : available M entry = true) :
    RefereeRows.available (localStencil M) entry = true := by
  cases entry with
  | none => rfl
  | some pair =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨pa, rest⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨pb, edge⟩ := Bool.and_eq_true_iff.1 rest
    obtain ⟨e, member, adjacent⟩ := List.any_eq_true.1 edge
    simp only [RefereeRows.available, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨proper_of_printed (M := M) (p := a) kinds pa, proper_of_printed (M := M) (p := b) kinds pb, ?_⟩
    rw [contact_eq, contact_eq]
    have on_graph {x y : Site} (near : (x,y) ∈ links (M.state e) e) :
        (x,y) ∈ skeleton (localStencil M).edges.toFinset (localStencil M).state :=
      Finset.mem_biUnion.2 ⟨e, List.mem_toFinset.2 member, mem_links near⟩
    exact (joined_sound adjacent).imp on_graph on_graph

private theorem available_on_graph {j : Tag} {w : Nat} {entry : Request}
    (h : available (stencil GateBits.models[j.val]! w) entry = true) :
    RefereeRows.available (packedStencil j w) entry = true := by
  rw [← packed j w]
  apply available_local ?_ h
  rw [packed]
  exact packed_kinds j w

/-- Read the same sign-dependent plan after the numbered stencil has
been placed on the vertices used by the graph surgery. -/
theorem Row.read {j : Tag} {w : Nat} (h : Row (stencil GateBits.models[j.val]! w)) :
    (packedStencil j w).RowBank := by
  rcases h with full | ⟨words, bad, plan, checked, requests, near⟩
  · exact full.read.1
  · exact RefereeRows.requested_bank (P := packedStencil j w) (M := stencil GateBits.models[j.val]! w)
      (words := words) (bad := bad) (plan := plan) (packed_kinds j w) (packed_rules j w)
      checked requests (List.all_eq_true.2 fun entry member => available_on_graph (List.all_eq_true.1 near entry member))

end Seven.GateSheet.Published
