module

public import Draft.Core.GateEdges
public import Draft.Core.MoveDegree

@[expose] public section

/-!
# The remaining boundary slots of a cluster gate

Every neighbour of a cluster vertex pays for a different original
neighbour inside the gate cut. Hence a cubic cluster vertex has no
boundary tip and a degree-two cluster vertex has at most one.
-/

namespace Seven.MoveFamily

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X) (o : Oriented G) (clean : NoGoodRun G K)
    (C : ArcPin.ArcSet)

local notation "S" => F.gateCut o clean C
local notation "B" => F.clusterGate o clean C

/-- Actual exterior neighbours of the cluster site z. -/
def tipsAt (z : ℕ) := nbs G z \ S

theorem mem_tips {z w : ℕ} (sub : C ⊆ F.graph) (zIn : z ∈ supp C) :
    w ∈ F.tipsAt o clean C z ↔ ∃ s, GatePiece.tip z w s ∈ (F.gateShape o clean C).pieces := by
  constructor
  · intro mem
    obtain ⟨edge,outer⟩ := mem_sdiff.1 mem
    obtain ⟨sg,near⟩ := nb_iff_sarc.1 (mem_nbs.1 edge)
    exact ⟨sg,(F.tip_iff o clean C sub).2 ⟨zIn,outer,near⟩⟩
  · rintro ⟨s,here⟩
    obtain ⟨_,outer,near⟩ := (F.tip_iff o clean C sub).1 here
    exact mem_sdiff.2 ⟨mem_nbs.2 near.nb,outer⟩

private theorem origin_inside {z t a : ℕ} (sub : C ⊆ F.graph) (legal : Oriented F.graph)
    (joined : Nb C z t) (paid : F.Origin z t a) : a ∈ S := by
  have key {m : LegMove} (hm : m ∈ F.moves) (touch : Nb C m.left m.right) : m.old ∈ C :=
    touch.resolve_left (fun wrong => legal _ _ (sub wrong) (mem_union_right _ (mem_image_of_mem LegMove.old hm)))
  have arm {m : LegMove} (hm : m ∈ F.moves) (key : m.old ∈ C) {v : ℕ} (inside : v ∈ m.arms) : v ∈ S :=
    mem_union_right _ (mem_biUnion.2 ⟨m.gate G,F.piece_member o clean C hm key,(m.inner_gate G).symm ▸ inside⟩)
  rcases paid with ⟨rfl,_,_⟩ | ⟨m,hm,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
  · exact mem_union_left _ joined.right_mem
  · exact arm hm (key hm joined) (mem_insert_self ..)
  · exact arm hm (key hm joined.symm) (mem_insert_of_mem (mem_singleton_self _))

theorem tip_bound (sub : C ⊆ F.graph) (legal : Oriented F.graph) (z : ℕ) :
    (F.tipsAt o clean C z).card + deg C z ≤ deg G z := by
  classical
  have pay (t : ℕ) (ht : t ∈ nbs C z) : ∃ a ∈ nbs G z ∩ S, F.Origin z t a := by
    have nb := mem_nbs.1 ht
    obtain ⟨a,charge⟩ := F.exists_origin (nb.mono sub)
    exact ⟨a,mem_inter.2 ⟨mem_nbs.2 (F.origin_edge charge),F.origin_inside o clean C sub legal nb charge⟩,charge⟩
  choose f atPay charged using pay
  let assign (t : ℕ) := if h : t ∈ nbs C z then f t h else 0
  have use {t : ℕ} (ht : t ∈ nbs C z) : assign t = f t ht := dite_eq_left ht
  have count : (nbs C z).card ≤ (nbs G z ∩ S).card := by
    apply card_le_card_of_injOn assign
    · intro t ht
      change assign t ∈ nbs G z ∩ S
      rw [use ht]
      exact atPay t ht
    · intro t ht u hu eq
      change assign t = assign u at eq
      rw [use ht,use hu] at eq
      exact F.deterministic (charged t ht) (eq.symm ▸ charged u hu)
  rw [deg_eq_card_nbs (legal.mono sub),deg_eq_card_nbs o,tipsAt]
  exact (Nat.add_le_add_left count _).trans_eq (card_sdiff_add_card_inter (nbs G z) S)

theorem cubic_no_tip (sub : C ⊆ F.graph) (legal : Oriented F.graph) (d : Subcubic G) {z : ℕ}
    (full : deg C z = 3) : F.tipsAt o clean C z = ∅ := by
  apply card_eq_zero.1
  have bound := F.tip_bound o clean C sub legal z
  have room := d z
  omega

theorem unique_tip (sub : C ⊆ F.graph) (legal : Oriented F.graph) (d : Subcubic G) {z x y : ℕ}
    (degree : 2 ≤ deg C z) (first : x ∈ F.tipsAt o clean C z) (last : y ∈ F.tipsAt o clean C z) : x = y := by
  have bound := F.tip_bound o clean C sub legal z
  have room := d z
  exact card_le_one_iff.1 (by omega : (F.tipsAt o clean C z).card ≤ 1) first last

end Seven.MoveFamily
