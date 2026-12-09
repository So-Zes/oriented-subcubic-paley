module

public import Draft.Core.GateNamedQueries
public import Draft.Core.GateLabelGeometry

@[expose] public section

/-!
# Placing matching requests from a numbered equality pattern

An indexed request uses only occurring representatives. Their physical
names form a matching, and every endpoint is an actual exterior label.
The tables specify a short arc or provide certificates for both senses.
-/

namespace Seven.GateTable

open Finset NamedQuery

namespace Physical

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}
    {i : InducedClusters.Index F.graph} {P : Stencil} {φ : ℕ → ℕ} (H : Physical F P φ i)
    (o : Oriented G) (clean : NoGoodRun G K) (d : Subcubic G) (legal : Oriented F.graph)
    (girth : Girth5 G) (cubic : ∀ v ∈ supp G, deg G v=3)
    (sites : ∀ m ∈ F.moves, m.firstSite ∈ X ∧ m.lastSite ∈ X)

local notation "C" => InducedClusters.cluster i
local notation "N" => P.names φ (contacts F o clean i φ)
local notation "name" => (named N : Slot P.kinds → ℕ)
local notation "loc" => Representatives.place name
local notation "cls" => Representatives.rep name
local notation "D" => F.gateCut o clean C

private theorem used_place {q : Query (Slot P.kinds)} (reps : UsesReps cls q) {e : Slot P.kinds × Slot P.kinds}
    (he : e ∈ q.direct ∪ q.ineq) : loc e.1=name e.1 ∧ loc e.2=name e.2 := by
  obtain ⟨a,b⟩ := reps e he
  exact ⟨by simpa only [a] using Representatives.place_rep name e.1,
    by simpa only [b] using Representatives.place_rep name e.2⟩

include H d legal girth cubic sites in
private theorem placed_signs {q : Query (Slot P.kinds)} (space : 4 ≤ (D).card) (ok : q.Legal 4)
    (reps : UsesReps cls q) : F.Signs o clean C (ren loc q.direct) (ren loc q.ineq) := by
  have combo : ren loc q.direct ∪ ren loc q.ineq=ren loc (q.direct∪q.ineq) := ren_union.symm
  obtain ⟨apart,diff⟩ := matched_image ok.1 loc (Representatives.injective name)
  have area := fun a : Slot P.kinds =>
    H.port_boundary o clean d legal girth cubic sites a.port (Port.in_range (P:=P) a.proper)
  refine ⟨(Finset.card_image_le).trans q.at_most_one,Finset.card_image_le.trans_lt (ok.2.trans_le space),
    combo.symm ▸ apart,combo.symm ▸ diff,?_⟩
  intro e he v hv
  obtain ⟨t,ht,rfl⟩ := mem_ren.1 (combo ▸ he)
  obtain ⟨a,b⟩ := used_place (P:=P) (φ:=φ) o clean reps ht
  rcases mem_insert.1 hv with rfl | h
  · exact a.symm ▸ (area t.1).label
  · exact (mem_singleton.1 h).symm ▸ b.symm ▸ (area t.2).label

include H d legal girth cubic sites in
private theorem short_sense {q : Query (Slot P.kinds)} (near : NamedNear P cls q) :
    ∀ e ∈ ren loc q.direct, GateShort G D e.1 e.2 := by
  intro e he
  obtain ⟨t,ht,rfl⟩ := mem_ren.1 he
  obtain ⟨a,b,first,last,edge⟩ := near t ht
  have one : loc t.1=name a := first ▸ Representatives.place_rep name a
  have two : loc t.2=name b := last ▸ Representatives.place_rep name b
  obtain ⟨_,u,ua⟩ := H.port_boundary o clean d legal girth cubic sites a.port (Port.in_range (P:=P) a.proper)
  obtain ⟨_,v,vb⟩ := H.port_boundary o clean d legal girth cubic sites b.port (Port.in_range (P:=P) b.proper)
  exact Or.inr ⟨_,u,_,v,one.symm ▸ ua.symm,H.near_place edge,two.symm ▸ vb⟩

include H d legal girth cubic sites in
theorem read_named {bad : List ℕ} {signs : ℕ} (space : 4 ≤ (D).card) (cover : Covers P.kinds P.rules bad)
    (known : ∀ j < P.kinds.length, P.kinds[j]?≠some .run → signs.testBit j=(N).toward j)
    (strategy : NamedStrategy P bad signs cls) : F.GateRow o clean C := by
  have pair (q : Query (Slot P.kinds)) (row : QueryRow P bad signs cls q) := And.intro
    (H.placed_signs o clean d legal girth cubic sites space row.legal row.used)
    (cover.named_certificate N (H.match_rules o clean d legal girth sites) known q row.used row.clear)
  cases strategy with
  | simple row =>
    have matching := H.match_rules o clean d legal girth sites
    cases row with
    | full forbidden =>
      apply MoveFamily.GateRow.full F o clean C (card_pos.1 (by omega))
      apply cover.physical N matching
      intro f _ _ member
      have test := List.all_eq_true.1 forbidden _ member
      simp [fits_signature ((N).normal f) known] at test
    | short a b pa pb near forbidden =>
      obtain ⟨aOut,u,ua⟩ := H.port_boundary o clean d legal girth cubic sites a (Port.in_range (P:=P) pa)
      obtain ⟨bOut,v,vb⟩ := H.port_boundary o clean d legal girth cubic sites b (Port.in_range (P:=P) pb)
      apply MoveFamily.GateRow.adjacent F o clean C girth ua (H.near_place near) vb u v aOut bOut
      apply cover.physical N matching
      intro f directed _
      exact short_clear pa pb forbidden N known f (qmap_singleton.1 directed)
  | short q row near =>
    obtain ⟨ok,cert⟩ := pair q row
    exact .short _ _ ok (H.short_sense o clean d legal girth cubic sites near) cert
  | either a b f g one two =>
    obtain ⟨s,c⟩ := pair _ one
    obtain ⟨t,e⟩ := pair _ two
    simp only [Query.direct,Option.toList_some,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,ren_singleton] at s t c e
    exact .either (loc a) (loc b) _ _ s t c e

end Physical
end Seven.GateTable
