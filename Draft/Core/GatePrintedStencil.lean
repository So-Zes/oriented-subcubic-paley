module

public import Draft.Core.GateFrameRecord
public import Draft.Core.GateMirrorRead
public import Draft.Core.GatePackedModel

@[expose] public section

/-! # Identifying every printed ternary stencil with its lightweight mirror -/

namespace Seven.GateSheet

open GateTable GateCore

def mode : GateMirror.Mode → GateTable.Mode
  | .direct => .direct
  | .mark => .mark
  | .run => .run

def source : GateMirror.Source → GateTable.Source
  | .tip z => .tip z
  | .moved e => .moved e

def localStencil (M : GateMirror.Stencil) : GateTable.Stencil :=
  ⟨M.tips,M.edges,fun e => mode (M.state e)⟩

private theorem not_direct (m : GateMirror.Mode) : (mode m != .direct)=(m != .direct) := by cases m <;> rfl

private theorem source_injective : Function.Injective source := by
  rintro (x | x) (y | y) h <;> simp_all [source]

private theorem ports (M : GateMirror.Stencil) : (localStencil M).ports=M.ports.map source := by
  simp [localStencil,GateTable.Stencil.ports,GateMirror.Stencil.ports,not_direct,List.map_append,List.map_map,Function.comp_def,source]

private theorem index (xs : List GateMirror.Source) (p : GateMirror.Source) :
    (xs.map source).idxOf (source p)=xs.idxOf p := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    by_cases eq : q=p
    · subst q; simp
    · have diff := source_injective.ne eq
      simp [eq,diff,ih]

private theorem address (M : GateMirror.Stencil) (s : GateMirror.Source) :
    (localStencil M).addr (source s)=M.addr s := by
  rw [GateTable.Stencil.addr,GateMirror.Stencil.addr,ports,index]

private theorem tip (M : GateMirror.Stencil) (z : ℕ) :
    (localStencil M).tipRule z=RefereeRows.rule (M.tipRule z) := by
  exact congrArg (GateTable.Rule.port .tip z z) (address M (.tip z))

private theorem edge (M : GateMirror.Stencil) (e : ℕ×ℕ) :
    (localStencil M).edgeRule e=RefereeRows.rule (M.edgeRule e) := by
  have slot : (localStencil M).addr (.moved e)=M.addr (.moved e) := address M (.moved e)
  cases val : M.state e <;>
    simp [GateTable.Stencil.edgeRule,GateMirror.Stencil.edgeRule,localStencil,val,mode,RefereeRows.rule,RefereeRows.kind] at slot ⊢ <;>
    exact slot

theorem rules (M : GateMirror.Stencil) : (localStencil M).rules=M.rules.map RefereeRows.rule := by
  change M.tips.map (localStencil M).tipRule ++ M.edges.map (localStencil M).edgeRule=_
  simp only [GateMirror.Stencil.rules,List.map_append,List.map_map,Function.comp_def]
  exact congrArg₂ List.append (List.map_congr_left (fun z _ => tip M z)) (List.map_congr_left (fun e _ => edge M e))

private theorem local_digit (d : ℕ) : mode (fromDigit d)=GateCore.fromDigit d := by
  by_cases z : d=0 <;> by_cases one : d=1 <;> simp [fromDigit,GateCore.fromDigit,mode,z,one]

private theorem decode (es : List (ℕ×ℕ)) (w : ℕ) (e : ℕ×ℕ) :
    mode (unpack es w e)=GateCore.unpack es w e := by
  induction es generalizing w with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x=e
    · simp [unpack,GateCore.unpack,eq,local_digit]
    · simp [unpack,GateCore.unpack,eq,ih]

private theorem models : ∀ j : Tag, GateBits.models[j.val]!.tips=tips j ∧ GateBits.models[j.val]!.arcs=numbers j := by
  decide +kernel

theorem packed (j : Tag) (w : ℕ) : localStencil (stencil GateBits.models[j.val]! w)=packedStencil j w := by
  let M := GateBits.models[j.val]!
  change ⟨M.tips,M.arcs,fun e => mode (unpack M.arcs w e)⟩=(⟨tips j,numbers j,GateCore.unpack (numbers j) w⟩ : GateTable.Stencil)
  rw [show M.tips=tips j from (models j).1,show M.arcs=numbers j from (models j).2]
  exact congrArg (GateTable.Stencil.mk (tips j) (numbers j)) (funext (decode _ w))

theorem packed_rules (j : Tag) (w : ℕ) :
    (packedStencil j w).rules=(stencil GateBits.models[j.val]! w).rules.map RefereeRows.rule := by
  rw [←packed j w,rules]

end Seven.GateSheet
