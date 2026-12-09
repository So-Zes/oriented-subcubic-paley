module

public import Draft.Core.GateCoverReverse
public import Draft.Core.GatePackedModel

@[expose] public section

/-! # Reversing every arc of the numbered alpha gate -/

namespace Seven.GateCore.AlphaReversal

open GateTable

private def reversedSource : Source → Source
  | .tip z => .tip z
  | .moved e => .moved e.swap

private def opposite (P : Stencil) : Stencil :=
  ⟨P.tips,P.edges.map Prod.swap,fun e => P.state e.swap⟩

private theorem source_injective : Function.Injective reversedSource := by
  rintro (x | x) (y | y) h <;> simp_all [reversedSource]

private theorem ports (P : Stencil) :
    (opposite P).ports=P.ports.map reversedSource := by
  simp [Stencil.ports,opposite,List.filter_map,Function.comp_def,reversedSource]

private theorem index (xs : List Source) (s : Source) :
    (xs.map reversedSource).idxOf (reversedSource s)=xs.idxOf s := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    by_cases eq : t=s
    · subst t
      simp
    · have diff := source_injective.ne eq
      simp [eq,diff,ih]

private theorem address (P : Stencil) (s : Source) :
    (opposite P).addr (reversedSource s)=P.addr s := by
  rw [Stencil.addr,Stencil.addr,ports,index]

private theorem kind (P : Stencil) (s : Source) :
    (opposite P).kind (reversedSource s)=P.kind s := by
  cases s <;> simp [Stencil.kind,reversedSource,opposite]

private theorem kinds (P : Stencil) : (opposite P).kinds=P.kinds := by
  rw [Stencil.kinds,Stencil.kinds,ports,List.map_map]
  exact List.map_congr_left fun s _ => kind P s

private theorem tip (P : Stencil) (z : ℕ) :
    (opposite P).tipRule z=(P.tipRule z).turned :=
  congrArg (Rule.port .tip z z) (address P (.tip z))

private theorem edge (P : Stencil) (e : ℕ × ℕ) :
    (opposite P).edgeRule e.swap=(P.edgeRule e).turned := by
  have state : (opposite P).state e.swap=P.state e := by simp [opposite]
  have slot : (opposite P).addr (.moved e.swap)=P.addr (.moved e) := address P (.moved e)
  cases h : P.state e <;> simp [Stencil.edgeRule,state,h,Rule.turned,slot]

private theorem rules (P : Stencil) : (opposite P).rules=P.rules.map Rule.turned := by
  change P.tips.map (opposite P).tipRule ++ (P.edges.map Prod.swap).map (opposite P).edgeRule=_
  simp only [Stencil.rules,List.map_append,List.map_map,Function.comp_def]
  exact congrArg₂ List.append (List.map_congr_left (fun z _ => tip P z))
    (List.map_congr_left (fun e _ => edge P e))

private theorem unpack_swap (es : List (ℕ × ℕ)) (w : ℕ) (e : ℕ × ℕ) :
    unpack (es.map Prod.swap) w e.swap=unpack es w e := by
  induction es generalizing w with
  | nil => rfl
  | cons a es ih => simp only [List.map_cons,unpack,Prod.swap_inj,ih]

private theorem packed (w : ℕ) : packedStencil 10 w=opposite (packedStencil 1 w) := by
  have sameTips : tips 10=tips 1 := by decide +kernel
  have sameArcs : numbers 10=(numbers 1).map Prod.swap := by decide +kernel
  change (⟨tips 10,numbers 10,unpack (numbers 10) w⟩ : Stencil)=
    ⟨tips 1,(numbers 1).map Prod.swap,fun e => unpack (numbers 1) w e.swap⟩
  rw [sameTips,sameArcs]
  apply congrArg (Stencil.mk _ _)
  funext e
  simpa only [Prod.swap_swap] using unpack_swap (numbers 1) w e.swap

/-- Each signed alpha stencil uses its actual tip at vertex four as the
first slot. Reversing the graph therefore preserves the normalized origin. -/
theorem covers {w : ℕ} {bad : List ℕ}
    (h : Covers (packedStencil 1 w).kinds (packedStencil 1 w).rules bad) :
    Covers (packedStencil 10 w).kinds (packedStencil 10 w).rules
      (bad.map (turnedCode (packedStencil 1 w).kinds)) := by
  rw [packed w,kinds,rules]
  apply h.turned _ (packedStencil 1 w).tagged
  have oneTip : tips 1=[4] := by decide +kernel
  simp [packedStencil,Stencil.kinds,Stencil.ports,oneTip,Stencil.kind]

end Seven.GateCore.AlphaReversal
