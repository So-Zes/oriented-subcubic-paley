module

public import Draft.Core.ForkContacts

@[expose] public section

/-! # Directions at fork contacts and legality of a directed gate request

Every internal site of the indexed route is pure. Its two neighbours on
opposite sides have the same arm type when they are internal too. An
oriented request from a type-0 contact to a type-1 contact is legal
even if one is a mixed leaf.
-/

namespace Seven.RouteIndex

open Finset

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {D : ℕ} {v : ℕ → ℕ} (I : RouteIndex G K D v)

include I

theorem same_type (ctx : TreeContext G K) (length : 0<D) {i : ℕ} (bound : i≤D)
    {p q : ℕ} (pOut : p ∉ K) (qOut : q ∉ K) (pNear : Nb G p (v i)) (qNear : Nb G q (v i)) :
    dir G p (v i) = dir G q (v i) := by
  have one : ∃ z ∈ K, Nb G (v i) z := by
    by_cases zero : i=0
    · subst i
      exact ⟨_,I.inside 1 (by omega),I.next 0 length⟩
    · have before := (I.next (i-1) (by omega)).symm
      rw [show i-1+1=i by omega] at before
      exact ⟨_,I.inside _ (by omega),before⟩
  obtain ⟨z,inK,near⟩ := one
  have blocks := (ctx.induced (I.inside _ bound) inK near).1
  have pn : p≠z := fun e => pOut (e.symm ▸ inK)
  have qn : q≠z := fun e => qOut (e.symm ▸ inK)
  rcases blocks.2 with h | h
  · exact ((sarc_false.2 (h p pn pNear.symm)).eq_dir ctx.oriented).symm.trans ((sarc_false.2 (h q qn qNear.symm)).eq_dir ctx.oriented)
  · exact ((sarc_true.2 (h p pn pNear.symm)).eq_dir ctx.oriented).symm.trans ((sarc_true.2 (h q qn qNear.symm)).eq_dir ctx.oriented)

theorem across_branch (o : Oriented G) {b : ℕ} (left : 1<b) (right : b+1<D)
    {p q : ℕ} (pNear : Nb G p (v (b-1))) (qNear : Nb G q (v (b+1))) :
    dir G p (v (b-1)) = dir G q (v (b+1)) := by
  obtain ⟨s,atB⟩ := pure_iff.1 (I.internal b (by omega) (by omega))
  have arm {x z : ℕ} (pure : Pure G x) (near : Nb G z x) (bridge : Nb G (v b) x) : dir G z x=s := by
    obtain ⟨t,through⟩ := pure_iff.1 pure
    exact ((through _ near.symm).symm.eq_dir o).symm.trans ((through _ bridge.symm).symm.unique o (atB _ bridge))
  have before := (I.next (b-1) (by omega)).symm
  rw [show b-1+1=b by omega] at before
  exact (arm (I.internal _ (by omega) (by omega)) pNear before).trans
    (arm (I.internal _ right (by omega)) qNear (I.next _ (by omega))).symm

theorem legal_request (o : Oriented G) (length : 2≤D) {i j : ℕ} (hi : i≤D) (hj : j≤D)
    {p q : ℕ} (pNear : Nb G p (v i)) (qNear : Nb G q (v j))
    (first : dir G p (v i)=false) (last : dir G q (v j)=true) : (v j,v i) ∉ G := by
  intro wrong
  have adj := I.adjacent i hi j hj (Nb.of_mem' wrong)
  have choice : (0 < i ∧ i<D) ∨ (0<j ∧ j<D) := by omega
  have p := sarc_dir pNear
  have q := sarc_dir qNear
  rw [first] at p
  rw [last] at q
  rcases choice with ⟨lo,top⟩ | ⟨lo,top⟩
  · obtain ⟨s,pure⟩ := pure_iff.1 (I.internal i top lo)
    have plus := (pure _ pNear.symm).unique o p.symm
    have minus := (pure _ (Nb.of_mem' wrong)).unique o (sarc_false.2 wrong)
    simp_all
  · obtain ⟨s,pure⟩ := pure_iff.1 (I.internal j top lo)
    have minus := (pure _ qNear.symm).unique o q.symm
    have plus := (pure _ (Nb.of_mem wrong)).unique o (sarc_true.2 wrong)
    simp_all

end Seven.RouteIndex

namespace Seven.TreeLegs

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}

theorem path_length (L : TreeLegs G K u w mid br) (large : 3≤K.card) : 2 ≤ mid.length+1 := by
  cases mid with
  | cons => simp
  | nil =>
    cases br with
    | none =>
      have k := L.shape.1
      rw [k] at large
      change 3 ≤ ([u,w] : List ℕ).toFinset.card at large
      have cap : (([u,w] : List ℕ).toFinset).card ≤ 2 := List.toFinset_card_le _
      omega
    | some br =>
      obtain ⟨b,q⟩ := br
      exact False.elim (List.not_mem_nil L.shape.1)

end Seven.TreeLegs
