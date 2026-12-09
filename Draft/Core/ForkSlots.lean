module

public import Draft.Core.ForkContacts

@[expose] public section

/-! # Exact occupancy of the four fork positions

A charge consists of its physical arm and path index. Storing the index
separates the four bins even when a branch neighbour is a leaf. Every
occupied arm in a saturated fork is thus counted exactly once.
-/

namespace Seven.ChargeSlots

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X} (S : ChargeSlots F)

def receipts (U R : Finset LegMove) :=
  U.image (fun m => (S.pos m,m.keep (S.keep m))) ∪ R.image (fun m => (S.spare m,m.other (S.keep m)))

theorem receipt_count {U R : Finset LegMove} (pu : U ⊆ F.moves) (pr : R ⊆ runs F) :
    (S.receipts U R).card=U.card+R.card := by
  have up := card_union_le (U.image (fun m => (S.pos m,m.keep (S.keep m)))) (R.image (fun m => (S.spare m,m.other (S.keep m))))
  have a := card_image_le (s:=U) (f:=fun m => (S.pos m,m.keep (S.keep m)))
  have b := card_image_le (s:=R) (f:=fun m => (S.spare m,m.other (S.keep m)))
  have below := F.charge S.keep (pool:=(S.receipts U R).image Prod.snd) pu (fun _ hm => (mem_filter.1 (pr hm)).1)
    (fun _ hm => (mem_filter.1 (pr hm)).2) (fun m hm => mem_image_of_mem Prod.snd
      (mem_union_left _ (mem_image_of_mem (fun t => (S.pos t,t.keep (S.keep t))) hm))) (fun m hm =>
      mem_image_of_mem Prod.snd (mem_union_right _ (mem_image_of_mem (fun t => (S.spare t,t.other (S.keep t))) hm)))
  exact le_antisymm (up.trans (Nat.add_le_add a b)) (below.trans card_image_le)

def coordinate (D b : ℕ) : Fin 4 → ℕ := ![0,D,b-1,b+1]

def available (D b : ℕ) (i : Fin 4) : Prop := i<2 ∨ (0<coordinate D b i ∧ coordinate D b i<D)

instance (D b : ℕ) (i : Fin 4) : Decidable (available D b i) := by unfold available; infer_instance

def bin (U R : Finset LegMove) (b : ℕ) (i : Fin 4) :=
  (S.receipts U R).filter (fun p => available S.length b i ∧ p.1=coordinate S.length b i)

private theorem unique_coordinate {D b : ℕ} (positive : 0<b) (end' : b<D) {i j : Fin 4}
    (hi : available D b i) (hj : available D b j) (eq : coordinate D b i=coordinate D b j) : i=j := by
  fin_cases i <;> fin_cases j <;> simp [available,coordinate] at hi hj eq ⊢ <;> omega

private theorem slot_of_mem {U R : Finset LegMove} (pu : U ⊆ F.moves) (pr : R ⊆ runs F)
    {p : ℕ × ℕ} (hp : p ∈ S.receipts U R) : p.2 ∈ S.atSlot p.1 := by
  rcases mem_union.1 hp with first | second
  · obtain ⟨m,hm,rfl⟩ := mem_image.1 first
    exact S.used m (pu hm)
  · obtain ⟨m,hm,rfl⟩ := mem_image.1 second
    exact S.second m (mem_filter.1 (pr hm)).1

theorem bin_capacity {U R : Finset LegMove} (pu : U ⊆ F.moves) (pr : R ⊆ runs F) (b : ℕ) (i : Fin 4) :
    (S.bin U R b i).card ≤ if i<2 then 2 else 1 := by
  by_cases enabled : available S.length b i
  · have count : (S.bin U R b i).card≤(S.atSlot (coordinate S.length b i)).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro p hp
        obtain ⟨paid,_,loc⟩ := mem_filter.1 hp
        exact loc ▸ S.slot_of_mem pu pr paid
      · intro p hp q hq eq
        exact Prod.ext ((mem_filter.1 hp).2.2.trans (mem_filter.1 hq).2.2.symm) eq
    by_cases low : i<2
    · rw [ite_eq_left low]
      fin_cases i
      exacts [count.trans S.head,count.trans S.last,by contradiction,by contradiction]
    · rw [ite_eq_right low]
      exact count.trans (S.inner _ (enabled.resolve_left low).1 (enabled.resolve_left low).2)
  · have void : S.bin U R b i=∅ := eq_empty_iff_forall_notMem.2 fun _ h => enabled (mem_filter.1 h).2.1
    simp [void]

theorem occupancy {U R : Finset LegMove} (pu : U ⊆ F.moves) (pr : R ⊆ runs F) {b : ℕ}
    (positive : 0<b) (end' : b<S.length) (kept : ∀ m ∈ U,
      S.pos m=0 ∨ S.pos m=S.length ∨ S.pos m=b-1 ∨ S.pos m=b+1)
    (spare : ∀ m ∈ R, S.spare m=0 ∨ S.spare m=S.length) :
    (S.bin U R b 0).card+(S.bin U R b 1).card+(S.bin U R b 2).card+(S.bin U R b 3).card=U.card+R.card := by
  let B := S.bin U R b
  have cover : univ.biUnion B=S.receipts U R := by
    apply Subset.antisymm (biUnion_subset.2 fun _ _ => filter_subset ..)
    intro p hp
    have point : p.1=0 ∨ p.1=S.length ∨ p.1=b-1 ∨ p.1=b+1 := by
      rcases mem_union.1 hp with h | h
      · obtain ⟨m,hm,rfl⟩ := mem_image.1 h
        exact kept _ hm
      · obtain ⟨m,hm,rfl⟩ := mem_image.1 h
        exact (spare _ hm).imp_right Or.inl
    have place {j : Fin 4} (h : available S.length b j) (eq : p.1=coordinate S.length b j) : p ∈ univ.biUnion B :=
      mem_biUnion.2 ⟨j,mem_univ _,mem_filter.2 ⟨hp,h,eq⟩⟩
    by_cases zero : p.1=0
    · exact place (j:=0) (Or.inl (by decide)) zero
    by_cases last : p.1=S.length
    · exact place (j:=1) (Or.inl (by decide)) last
    rcases (point.resolve_left zero).resolve_left last with near | near
    · exact place (j:=2) (Or.inr ⟨by change 0<b-1; omega,by change b-1<S.length; omega⟩) near
    · exact place (j:=3) (Or.inr ⟨by change 0<b+1; omega,by change b+1<S.length; omega⟩) near
  have separate : (↑(univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint B := by
    intro i _ j _ ne
    apply disjoint_left.2
    intro x hx hy
    exact ne (unique_coordinate positive end' (mem_filter.1 hx).2.1 (mem_filter.1 hy).2.1
      ((mem_filter.1 hx).2.2.symm.trans (mem_filter.1 hy).2.2))
  have cnt := card_biUnion (s:=univ) (t:=B) separate
  rw [cover,S.receipt_count pu pr,Fin.sum_univ_four] at cnt
  simpa [B,Nat.add_assoc] using cnt.symm

theorem saturated {U R : Finset LegMove} (pu : U ⊆ F.moves) (pr : R ⊆ runs F) {b : ℕ}
    (n : (S.bin U R b 0).card+(S.bin U R b 1).card+(S.bin U R b 2).card+(S.bin U R b 3).card=6) :
    (S.bin U R b 0).card=2 ∧ (S.bin U R b 1).card=2 ∧ (S.bin U R b 2).card=1 ∧ (S.bin U R b 3).card=1 ∧
      1<b ∧ b+1<S.length := by
  have a : (S.bin U R b 0).card≤2 := S.bin_capacity pu pr b 0
  have c : (S.bin U R b 1).card≤2 := S.bin_capacity pu pr b 1
  have e : (S.bin U R b 2).card≤1 := S.bin_capacity pu pr b 2
  have f : (S.bin U R b 3).card≤1 := S.bin_capacity pu pr b 3
  have valid {i : Fin 4} (h : 0<(S.bin U R b i).card) : available S.length b i := by
    obtain ⟨x,hx⟩ := card_pos.1 h
    exact (mem_filter.1 hx).2.1
  have left := valid (i:=2) (by omega)
  have right := valid (i:=3) (by omega)
  simp [available,coordinate] at left right
  omega

end Seven.ChargeSlots
