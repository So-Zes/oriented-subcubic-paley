module

public import Draft.Core.GatePublishedFull

@[expose] public section

/-! # The numbered exterior requests in a published gate certificate -/

namespace Seven.GateSheet.Published

abbrev Site := Sum Nat ((Nat × Nat) × Bool)
abbrev Request := Option (GateMirror.Port × GateMirror.Port)

def links (mode : GateMirror.Mode) (e : Nat × Nat) : List (Site × Site) :=
  let x := Sum.inl e.1
  let y := Sum.inl e.2
  let a := Sum.inr (e, false)
  let b := Sum.inr (e, true)
  match mode with
  | .direct => [(x,y)]
  | .mark => [(y,a),(a,x)]
  | .run => [(y,a),(a,b),(b,x)]

def contact (P : GateMirror.Stencil) (p : GateMirror.Port) : Site :=
  match P.ports.getD p.slot (.tip 0) with
  | .tip z => .inl z
  | .moved e => .inr (e, match p with | .first _ => false | .last _ => true)

def proper (ks : List GateMirror.Kind) : GateMirror.Port → Bool
  | .first i => decide (i < ks.length)
  | .last i => ks[i]? == some .run

def joined (x y : Site) (l : List (Site × Site)) : Bool :=
  l.any fun e => decide (e = (x,y)) || decide (e = (y,x))

theorem joined_sound {x y : Site} {l : List (Site × Site)} (h : joined x y l = true) :
    (x,y) ∈ l ∨ (y,x) ∈ l := by
  obtain ⟨e, member, hit⟩ := List.any_eq_true.1 h
  rcases Bool.or_eq_true_iff.1 hit with forward | backward
  · exact Or.inl ((of_decide_eq_true forward) ▸ member)
  · exact Or.inr ((of_decide_eq_true backward) ▸ member)

def available (P : GateMirror.Stencil) : Request → Bool
  | none => true
  | some (a,b) =>
    let x := contact P a
    let y := contact P b
    proper P.kinds a && (proper P.kinds b && P.edges.any fun e => joined x y (links (P.state e) e))

def Row (P : GateMirror.Stencil) : Prop :=
  PublishedFull P ∨ ∃ (words bad : List Nat) (plan : List Request),
    GateMirror.coverage (GateMirror.radices P.kinds) P.rules words ||| GateMirror.exceptions bad =
      Slice.ones (GateMirror.radices P.kinds) ∧ GateMirror.planCheck P.kinds bad plan = true ∧
      plan.all (available P) = true

theorem Row.of_plan (P M : GateMirror.Stencil) (words bad : List Nat) (plan : List Request)
    (slots : P.kinds = M.kinds) (rules : P.rules = M.rules)
    (checked : GateMirror.coverage (GateMirror.radices M.kinds) M.rules words ||| GateMirror.exceptions bad =
      Slice.ones (GateMirror.radices M.kinds)) (requests : GateMirror.planCheck M.kinds bad plan = true)
    (near : plan.all (available P) = true) : Row P :=
  Or.inr ⟨words, bad, plan, by simpa only [slots, rules] using checked,
    by simpa only [slots] using requests, near⟩

end Seven.GateSheet.Published
