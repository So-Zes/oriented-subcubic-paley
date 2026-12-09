module

public import Draft.Core.GateSymmetryRecord
public import Draft.Core.GateFrameAttachment
public import Draft.Core.GateG1Renaming
public import Draft.Core.GateG1Supply

@[expose] public section

/-! # Reading a complete G1 row after a checked vertex and port permutation -/

namespace Seven.GateSheet

open GateTable GateCore

def Names.actual (n : Names) : GateRenaming := ⟨n.sites,n.ports,n.fromPorts⟩

private theorem moved_rule (n : Names) (r : GateMirror.Rule) :
    RefereeRows.rule (n.sourceRule r)=n.actual.sourceRule (RefereeRows.rule r) := by
  cases r <;> rfl

private theorem back (n : Names) (r : GateMirror.Rule) : n.returns r=n.actual.returns (RefereeRows.rule r) := by
  cases r <;> rfl

theorem Names.valid {n : Names} {src dst : List GateMirror.Rule} (h : n.matchesRows src dst=true) :
    n.actual.valid (src.map RefereeRows.rule) (dst.map RefereeRows.rule)=true := by
  apply List.all_eq_true.2
  intro q member
  obtain ⟨p,hp,rfl⟩ := List.mem_map.1 member
  obtain ⟨found,arrived⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h p hp)
  apply Bool.and_eq_true_iff.2
  exact ⟨decide_eq_true (moved_rule n p ▸ List.mem_map_of_mem (f:=RefereeRows.rule) (of_decide_eq_true found)),
    back n p ▸ arrived⟩

private theorem orient_rules (rs : List GateMirror.Rule) (rev : Bool) :
    (rs.map (orient rev)).map RefereeRows.rule =
      if rev then (rs.map RefereeRows.rule).map Rule.turned else rs.map RefereeRows.rule := by
  cases rev
  · simp [orient]
  · simp [orient,List.map_map,Function.comp_def,turned_rule]

theorem Reordered.named {j : Tag} {w : ℕ} (full : G1FullRows) (receipt : Reordered GateBits.models[j.val]! w) :
    (packedStencil j w).NamedBank := by
  obtain ⟨r,rfl,ok⟩ := receipt
  obtain ⟨which,trace⟩ := Bool.and_eq_true_iff.1 ok
  obtain ⟨tag,printed⟩ := Bool.and_eq_true_iff.1 which
  have sourceCover := full r.sourceTag r.sourceWord (of_decide_eq_true tag) (of_decide_eq_true printed)
  have route := Names.valid trace
  rw [orient_rules,←packed_rules,←packed_rules] at route
  apply Stencil.NamedBank.empty
  cases rev : r.rev with
  | false =>
    simp only [rev,Bool.false_eq_true,ite_false] at route
    exact sourceCover.renamed_full r.names.actual route
  | true =>
    simp only [rev,ite_true] at route
    exact (sourceCover.renamed_full r.names.actual route).unturned_full (packedStencil j r.word).tagged

end Seven.GateSheet
