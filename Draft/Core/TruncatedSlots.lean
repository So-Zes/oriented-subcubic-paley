module

public import Draft.Core.SlotCounts

@[expose] public section

/-!
# The three bounds for a truncated reduction

All but at most one run charge the active leaf. Every forbidden kept arm
comes from zero, k−1 or k. When there are at least two runs, the additional
leaf charge saves the last forbidden position.
-/

namespace Seven.ChargeSlots

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X} (S : ChargeSlots F)

theorem trunc_budget {k l : ℕ} (start : 0<k) (end' : k<S.length)
    (bound : ∀ m ∈ F.moves, S.pos m≤k) (rest : ∀ m ∈ runs F, S.pos m=k ∨ S.spare m=0) :
    (PinRange.truncation k l).Budget (S.forbidden (.truncation k l)).card (runs F).card := by
  classical
  let R := runs F
  let U := S.forbidden (.truncation k l)
  let last := R.filter fun m => S.pos m=k
  let prev := R.filter fun m => S.pos m≠k
  have sum : last.card+prev.card=R.card := card_filter_add_card_filter_not ..
  have last_one : last.card≤1 := by
    apply card_le_one.2
    intro a ha b hb
    obtain ⟨ar,ai⟩ := mem_filter.1 ha
    obtain ⟨br,bi⟩ := mem_filter.1 hb
    have aIn := (mem_filter.1 ar).1
    have bIn := (mem_filter.1 br).1
    have single := card_le_one.1 (S.inner k start end')
    apply F.keep_inj S.keep aIn bIn
    exact single _ (ai ▸ S.used a aIn) _ (bi ▸ S.used b bIn)
  have prevSub : prev ⊆ R := filter_subset ..
  have chargeZero (m : LegMove) (hm : m ∈ prev) : m.other (S.keep m) ∈ S.atSlot 0 := by
    obtain ⟨run,ne⟩ := mem_filter.1 hm
    have at0 := (rest m run).resolve_left ne
    exact at0 ▸ S.second m (mem_filter.1 run).1
  have prev_two : prev.card ≤ 2 := (S.run_slots prevSub chargeZero).trans S.head
  let pool := S.atSlot 0 ∪ (S.atInner (k-1) ∪ S.atSlot k)
  have cap : pool.card≤4 := by
    have a := card_union_le (S.atSlot 0) (S.atInner (k-1) ∪ S.atSlot k)
    have b := card_union_le (S.atInner (k-1)) (S.atSlot k)
    have e := S.head; have f := S.cap_inner (k-1); have g := S.inner k start end'
    dsimp only [pool]; omega
  have total : U.card + prev.card ≤ 4 := by
    apply le_trans (S.total (range := .truncation k l) (R := prev) (pool := pool) prevSub ?_ ?_) cap
    · intro m hm
      obtain ⟨mem,notUsable⟩ := mem_filter.1 hm
      change ¬ (0<S.pos m ∧ S.pos m+2≤k) at notUsable
      have used := S.used m mem
      have before := bound m mem
      by_cases zero : S.pos m=0
      · exact mem_union_left _ (zero ▸ used)
      by_cases final : S.pos m=k
      · exact mem_union_right _ (mem_union_right _ (final ▸ used))
      have other : S.pos m=k-1 := by omega
      apply mem_union_right _ (mem_union_left _ ?_)
      simpa [atInner,show 0<k-1 by omega,show k-1<S.length by omega,other] using used
    · exact fun m hm => mem_union_left _ (chargeZero m hm)
  change R.card ≤ 3 ∧ U.card ≤ 4 ∧ (2 ≤ R.card → U.card ≤ 3)
  omega

end Seven.ChargeSlots
