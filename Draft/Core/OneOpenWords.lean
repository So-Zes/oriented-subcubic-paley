module

public import Draft.Core.OpenRowRules

@[expose] public section

/-!
# Arbitrary-length words with one open arm

The three live auxiliary colours are kept throughout the word. Each
actual terminal front contains a checked representative row. Closing
the run or the shared arm leaves at least three site colours, enough
to satisfy the other ordinary mark at a leaf.
-/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.OneOpen

open Finset CleanWindow PathWord

private theorem view_meet (m n : Mask) : view (meet m n) = view m ∩ view n := by ext; simp

private theorem view_spread (s : Bool) (m : Mask) : view (sweep s m) = PathWord.spread s (view m) := by
  ext x
  simp [bit_sweep]

private theorem view_neighbours (s : Bool) (c : CleanWindow.Colour) :
    view (neighbourhood s c) = PathWord.row s c := by ext; simp

theorem start_covered [Tables scalarRows] (t : Bool) {M : PathWord.Colours} (size : M.card = 5) : Covered t false (start t M) := by
  obtain ⟨q,same⟩ := mark_code M size
  obtain ⟨i,checked⟩ := Tables.start t q
  obtain ⟨type,prev,rows⟩ := read checked
  refine ⟨i,type,prev,?_⟩
  intro j x hit
  have yes := mem_view.2 (rows j x hit)
  simpa only [startRows,view_spread,view_meet,view_neighbours,same,start] using yes

theorem step_covered [Tables scalarRows] {U : Front} {t p : Bool} (live : Covered t p U) (l : Letter)
    (legal : p = false ∨ pinned l = false) : Covered (!t) (pinned l) (advance t l U) := by
  obtain ⟨i,rowType,prev,rows⟩ := live
  have allowed : previous (Tables.record i) = false ∨ pinned l = false := by
    rcases legal with old | free
    · left
      apply Bool.eq_false_iff.2
      exact fun yes => Bool.false_ne_true (old.symm.trans (prev yes))
    · exact Or.inr free
  obtain ⟨i',ok⟩ := Tables.step i l allowed
  obtain ⟨type,flag,smaller⟩ := read ok
  refine ⟨i',type.trans (congrArg Bool.not rowType),flag,?_⟩
  intro j x hit
  have yes := smaller j x hit
  simp only [nextRows,bit_sweep,bit_meet,rowType] at yes
  obtain ⟨a,⟨atI,pal⟩,arc⟩ := yes
  exact mem_spread.2 ⟨a,mem_inter.2 ⟨rows j a atI,mem_view.2 pal⟩,arc⟩

theorem scan_covered [Tables scalarRows] {t p : Bool} {U : Front} (live : Covered t p U) (ls : List Letter)
    (legal : Legal p ls) : ∃ flag, Covered (scan t U ls).1 flag (scan t U ls).2 := by
  induction ls generalizing U p t with
  | nil => exact ⟨p,live⟩
  | cons l ls ih => exact ih (step_covered live l legal.1) legal.2

def closeFront (U : Front) (last : Slot → Mask) : PathWord.Colours := univ.biUnion fun j => U j ∩ view (last j)

private theorem close_include [Tables scalarRows] {U : Front} {i : State} (last : Slot → Mask)
    (rows : ∀ j x, bit (rowAt (Tables.record i) j) x = true → x ∈ U j) :
    view (collected (Tables.record i) last) ⊆ closeFront U last := by
  intro x hx
  obtain ⟨j,inside,permitted⟩ := bit_collected.1 (mem_view.1 hx)
  exact mem_biUnion.2 ⟨j,mem_univ _,mem_inter.2 ⟨rows j x inside,mem_view.2 permitted⟩⟩

theorem run_size [Tables scalarRows] {t p : Bool} {U : Front} (live : Covered t p U) {r : CleanWindow.Colour} (out : paley r 0) :
    3 ≤ (closeFront U (closing r)).card := by
  obtain ⟨i,_,_,rows⟩ := live
  exact ((large_sound _).1 (Tables.run_ends i r (bit_neighbourhood.2 (incident_false.2 out)))).trans
    (card_le_card (close_include _ rows))

theorem shared_size [Tables scalarRows] {p : Bool} {U : Front} (live : Covered false p U) :
    3 ≤ (closeFront U (fun j => neighbourhood true (arm j))).card := by
  obtain ⟨i,type,_,rows⟩ := live
  exact ((large_sound _).1 (Tables.shared_ends i type)).trans (card_le_card (close_include _ rows))

theorem close_mark {U : Front} {last : Slot → Mask} (size : 3 ≤ (closeFront U last).card)
    {M : PathWord.Colours} (mark : M.card = 5) : ∃ j x, x ∈ U j ∧ x ∈ view (last j) ∧ x ∈ M := by
  have count := inter_count (closeFront U last) M
  have nonempty : ((closeFront U last) ∩ M).Nonempty := card_pos.1 (by omega)
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨closed,marked⟩ := mem_inter.1 hx
  obtain ⟨j,_,fit⟩ := mem_biUnion.1 closed
  exact ⟨j,x,(mem_inter.1 fit).1,(mem_inter.1 fit).2,marked⟩

end Seven.OneOpen
