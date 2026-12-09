module

public import Draft.Core.DoubleLeafHistory
public import Draft.Core.TruncationHistory

@[expose] public section

/-! # The two earlier runs of a truncation, listed in closing order -/

variable {scalarRows : Seven.OneOpen.State → ℕ} {fixedRows : Bool → Seven.OneOpen.Front → Prop}

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel
local notation "R" => reduction T ctx d clean hK oH dH same

theorem two_earlier_runs [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] [OneOpen.Truncated.EndRows fixedRows] (ok : (R).Admissible ps) {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) {k l : ℕ} (range : sel.range=.truncation k l) (shared : C.sharedVariables=∅)
    {m e b : LegMove} (run : m ∈ C.openRuns) (low : lowSite sel m=k) (high : highSite sel m=l)
    (early : C.openRuns.erase m={e,b}) (different : e≠b) (sorted : highSite sel e < highSite sel b)
    (before : ∀ t ∈ C.openRuns.erase m, lowSite sel t=0 ∧ highSite sel t<k)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) : (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  let j := highSite sel e
  let h := highSite sel b
  have one : e ∈ C.openRuns.erase m := early.symm ▸ mem_insert_self ..
  have two : b ∈ C.openRuns.erase m := early.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have eIn := (mem_erase.1 one).2
  have bIn := (mem_erase.1 two).2
  obtain ⟨e0,ej⟩ := before e one
  obtain ⟨b0,bh⟩ := before b two
  have first := separated_indices T ctx C eIn
  rw [e0] at first
  have positive : 0 < j := by dsimp only [j]; omega
  have jh : j < h := sorted
  have lastEnd : h < k := bh
  have total := sel.truncation_extent range
  have gap := separated_indices T ctx C run
  rw [low,high] at gap
  obtain ⟨F⟩ := leaf_frame T ctx d clean C eIn e0
  obtain ⟨J⟩ := leaf_frame T ctx d clean C bIn b0
  have regular (i : ℕ) (pos : 0 < i) (hi : i < k) (notJ : i≠j) (notH : i≠h) : OrdinaryAt (T:=T) C i := by
    refine ⟨by rw [range]; exact hi,fun z here => regular_between T ctx d clean C failure S ends pos (by omega) ?_ here⟩
    intro t ht
    by_cases eq : t=m
    · subst t
      rw [low,high]
      omega
    · have member : t ∈ C.openRuns.erase m := mem_erase.2 ⟨eq,ht⟩
      have possible : t=e ∨ t=b := by simpa only [early,mem_insert,mem_singleton] using member
      rcases possible with rfl | rfl
      · exact ⟨by simpa only [e0] using pos.ne',notJ⟩
      · exact ⟨by simpa only [b0] using pos.ne',notH⟩
  have marked (lt : h+1<k) (p : ℕ) (here : Interior G V (v (k-1)) p) : p ∈ C.arms := by
    obtain ⟨small,barrier,apart⟩ := truncation_barrier (sel:=sel) ctx range
    exact marked_at_barrier T ctx d clean hK oH dH same C ok (by omega) small barrier apart here
      ((regular _ (by omega) (by omega) (by omega) (by omega)).2 _ here)
  apply front_of_history T ctx d clean hK oH dH same C ok failure S ends range shared run low high before order
  intro f required
  obtain ⟨U,width,draw⟩ := double_leaf_history T ctx d clean hK oH dH same C ok positive jh lastEnd (by omega)
    different eIn bIn F J regular marked order f required
  exact ⟨U,width,by simpa only [earlyArms,earlyLinks,early,biUnion_insert,singleton_biUnion] using draw⟩

end Seven.LegCut
