module

public import Draft.Core.MoveCharges
public import Draft.Core.ClusterReduction

@[expose] public section

/-!
# Charging the pin budgets at a selected cut

All runs except a truncation's distinguished run charge an endpoint slot.
The forbidden kept arms are confined to the endpoint slots, the two
neighbours of a branch, or the final two slots of a truncated prefix.
-/

namespace Seven

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ}

structure ChargeSlots (F : MoveFamily G K X) where
  length : ℕ
  keep : LegMove → Bool
  pos : LegMove → ℕ
  spare : LegMove → ℕ
  atSlot : ℕ → Finset ℕ
  bound : ∀ m ∈ F.moves, pos m ≤ length
  used : ∀ m ∈ F.moves, m.keep (keep m) ∈ atSlot (pos m)
  second : ∀ m ∈ F.moves, m.other (keep m) ∈ atSlot (spare m)
  head : (atSlot 0).card ≤ 2
  last : (atSlot length).card ≤ 2
  inner : ∀ i, 0 < i → i<length → (atSlot i).card ≤ 1

namespace ChargeSlots
open scoped Classical
variable {F : MoveFamily G K X} (S : ChargeSlots F)

noncomputable def forbidden (range : PinRange) : Finset LegMove := by
  classical
  exact F.moves.filter fun m => ¬ range.Allows (S.pos m)

def runs (F : MoveFamily G K X) := F.moves.filter fun m => m.first≠m.last

include S in
theorem run_slots {R : Finset LegMove} {pool : Finset ℕ} (sub : R ⊆ runs F)
    (charges : ∀ m ∈ R, m.other (S.keep m) ∈ pool) : R.card ≤ pool.card := by
  have bound := F.charge S.keep (U := ∅) (Finset.empty_subset _) (fun _ h => (mem_filter.1 (sub h)).1)
    (fun _ h => (mem_filter.1 (sub h)).2) (by simp) charges
  simpa using bound

def ends := S.atSlot 0 ∪ S.atSlot S.length

private theorem cap_ends : S.ends.card ≤ 4 := by
  have total := card_union_le (S.atSlot 0) (S.atSlot S.length)
  have a := S.head
  have b := S.last
  dsimp only [ends]
  omega

private theorem end_at {m : LegMove} (h : m ∈ F.moves) (move : S.spare m=0 ∨ S.spare m=S.length) :
    m.other (S.keep m) ∈ S.ends :=
  move.elim (fun eq => mem_union_left _ (eq ▸ S.second m h)) (fun eq => mem_union_right _ (eq ▸ S.second m h))

theorem total {R : Finset LegMove} {pool : Finset ℕ} {range : PinRange} (sub : R ⊆ runs F)
    (kept : ∀ m ∈ S.forbidden range, m.keep (S.keep m) ∈ pool)
    (other : ∀ m ∈ R, m.other (S.keep m) ∈ pool) : (S.forbidden range).card + R.card ≤ pool.card :=
  F.charge S.keep (fun _ h => (mem_filter.1 h).1) (fun _ h => (mem_filter.1 (sub h)).1)
    (fun _ h => (mem_filter.1 (sub h)).2) kept other

theorem full_budget (atEnd : ∀ m ∈ runs F, S.spare m=0 ∨ S.spare m=S.length) :
    (PinRange.fullPath S.length).Budget (S.forbidden (.fullPath S.length)).card (runs F).card := by
  apply le_trans (S.total (R := runs F) (pool := S.ends) Subset.rfl ?_ ?_) S.cap_ends
  · intro m hm
    obtain ⟨mem,notUsable⟩ := mem_filter.1 hm
    change ¬ (0<S.pos m ∧ S.pos m<S.length) at notUsable
    have bound := S.bound m mem
    by_cases zero : S.pos m=0
    · exact mem_union_left _ (zero ▸ S.used m mem)
    · exact mem_union_right _ ((by omega : S.pos m=S.length) ▸ S.used m mem)
  · exact fun m hm => S.end_at (mem_filter.1 hm).1 (atEnd m hm)

def atInner (i : ℕ) := if 0 < i ∧ i<S.length then S.atSlot i else ∅

theorem cap_inner (i : ℕ) : (S.atInner i).card ≤ 1 := by
  by_cases h : 0 < i ∧ i<S.length
  · simpa [atInner,h] using S.inner i h.1 h.2
  · simp [atInner,h]

theorem fork_budget (b : ℕ) (clear : ∀ m ∈ F.moves, S.pos m≠b)
    (atEnd : ∀ m ∈ runs F, S.spare m=0 ∨ S.spare m=S.length) :
    (PinRange.fork S.length b).Budget (S.forbidden (.fork S.length b)).card (runs F).card := by
  let pool := S.ends ∪ (S.atInner (b-1) ∪ S.atInner (b+1))
  have inside {i : ℕ} (h : i=b-1 ∨ i=b+1) (pos : 0 < i) (end' : i<S.length) {z} (mem : z ∈ S.atSlot i) : z ∈ pool := by
    have inner : z ∈ S.atInner i := by simp [atInner,pos,end',mem]
    exact mem_union_right _ (h.elim (fun eq => mem_union_left _ (eq ▸ inner)) (fun eq => mem_union_right _ (eq ▸ inner)))
  have cap : pool.card ≤ 6 := by
    have a := card_union_le S.ends (S.atInner (b-1) ∪ S.atInner (b+1))
    have c := card_union_le (S.atInner (b-1)) (S.atInner (b+1))
    have x := S.cap_ends; have y := S.cap_inner (b-1); have z := S.cap_inner (b+1)
    dsimp only [pool]; omega
  apply le_trans (S.total (R := runs F) (pool := pool) Subset.rfl ?_ ?_) cap
  · intro m hm
    obtain ⟨mem,notUsable⟩ := mem_filter.1 hm
    change ¬ (0<S.pos m ∧ S.pos m<S.length ∧ 2 ≤ Nat.dist (S.pos m) b) at notUsable
    have bound := S.bound m mem
    by_cases zero : S.pos m=0
    · exact mem_union_left _ (mem_union_left _ (zero ▸ S.used m mem))
    by_cases last : S.pos m=S.length
    · exact mem_union_left _ (mem_union_right _ (last ▸ S.used m mem))
    have away := clear m mem
    simp only [Nat.dist] at notUsable
    exact inside (by omega) (by omega) (by omega) (S.used m mem)
  · exact fun m hm => mem_union_left _ (S.end_at (mem_filter.1 hm).1 (atEnd m hm))

end ChargeSlots
end Seven
