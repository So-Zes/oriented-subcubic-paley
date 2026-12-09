module

public import Draft.Core.GateFrameRecord
public import Draft.Core.GateG1Codes

@[expose] public section

/-! # Pure rule and slot checks for an alternative numbering of a complete G1 row -/

namespace Seven.GateSheet

structure Names where
  sites : List Nat
  ports : List Nat
  fromPorts : List Nat

def Names.sourceRule (n : Names) : GateMirror.Rule → GateMirror.Rule
  | .direct u v => .direct (n.sites.getD u 0) (n.sites.getD v 0)
  | .port k u v j => .port k (n.sites.getD u 0) (n.sites.getD v 0) (n.ports.getD j 0)

def Names.returns (n : Names) : GateMirror.Rule → Bool
  | .direct .. => true
  | .port _ _ _ j => n.fromPorts.getD (n.ports.getD j 0) 0==j

def Names.matchesRows (n : Names) (src dst : List GateMirror.Rule) : Bool :=
  dst.all fun r => decide (n.sourceRule r ∈ src) && n.returns r

structure Reorder where
  word : Nat
  sourceTag : Fin 13
  sourceWord : Nat
  rev : Bool
  names : Names

def Reorder.valid (r : Reorder) (target : GateBits.PrintModel) : Bool :=
  decide (r.sourceTag=8 ∨ r.sourceTag=5 ∨ r.sourceTag=6) &&
    decide (r.sourceWord ∈ GateG1.codes r.sourceTag.val) &&
    r.names.matchesRows (stencil GateBits.models[r.sourceTag.val]! r.sourceWord).rules
      ((stencil target r.word).rules.map (orient r.rev))

def Reordered (m : GateBits.PrintModel) (w : Nat) : Prop :=
  ∃ r : Reorder, r.word=w ∧ r.valid m=true

theorem reordered {m : GateBits.PrintModel} {rs : List Reorder}
    (valid : rs.all (fun r => r.valid m)=true) {w : Nat} (mem : w ∈ rs.map Reorder.word) : Reordered m w := by
  obtain ⟨r,member,eq⟩ := List.mem_map.1 mem
  exact ⟨r,eq,List.all_eq_true.1 valid r member⟩

end Seven.GateSheet
