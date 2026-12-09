module

public import Draft.Core.RetainedLeafArm
public import Draft.Core.SharedTruncationHistory

@[expose] public section

/-! # Closing the earlier run of a shared-arm truncation -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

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

theorem shared_earlier_run [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] (ok : (R).Admissible ps) {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) {k l D : ℕ} (shape : sel.range=.truncation k l) (shared : D ∈ C.sharedVariables)
    {m e : LegMove} (run : m ∈ C.openRuns) (low : lowSite sel m=k) (high : highSite sel m=l)
    (early : C.openRuns.erase m={e}) (left : lowSite sel e=0) (right : highSite sel e<k)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) :
    (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  let j := highSite sel e
  have eIn : e ∈ C.openRuns.erase m := early.symm ▸ mem_singleton_self _
  have listed := (mem_erase.1 eIn).2
  have total := sel.truncation_extent shape
  have positive := (sel.anchor_start shape).1
  have gap := separated_indices T ctx C run
  rw [low,high] at gap
  have initial := separated_indices T ctx C listed
  rw [left] at initial
  have bounds : 0 < j ∧ j < k := ⟨by dsimp only [j]; omega,right⟩
  have orderE := site_order sel e
  rw [left] at orderE
  obtain ⟨a,b,q,r,s,frame,qOut,rOut⟩ := indexed_run_ports T ctx d clean C listed orderE
  let F : RunView G C.conditions V C.openVariables (v 0) (v j) e := ⟨a,b,q,r,s,frame,qOut,rOut⟩
  have regular (i : ℕ) (lo : 0 < i) (hi : i < k) (skip : i≠j) : OrdinaryAt (T:=T) C i := by
    refine ⟨by rw [shape]; exact hi,fun z here => regular_between T ctx d clean C failure S ends lo (by omega) ?_ here⟩
    intro t ht
    by_cases eq : t=m
    · subst t
      rw [low,high]
      omega
    · obtain rfl : t=e := mem_singleton.1 (early ▸ mem_erase.2 ⟨eq,ht⟩)
      exact ⟨by simpa only [left] using lo.ne',skip⟩
  have marked (lt : j+1<k) (p : ℕ) (here : Interior G V (v (k-1)) p) : p ∈ C.arms := by
    obtain ⟨small,barrier,apart⟩ := truncation_barrier (sel:=sel) ctx shape
    exact marked_at_barrier T ctx d clean hK oH dH same C ok (by omega) small barrier apart here
      ((regular _ (by omega) (by omega) (by omega)).2 _ here)
  obtain ⟨_,_,_,_,start,_,_,_,_⟩ := shared_ports (T:=T) (ctx:=ctx) (d:=d) (clean:=clean) (C:=C) failure S ends shared
  apply shared_front_of_history T ctx d clean C failure S ends shape run low high shared order
  intro f req Y straight
  obtain ⟨U,live,read⟩ := retained_after_short T ctx d clean hK oH dH same C ok bounds.1 bounds.2 (by omega)
    listed F (mem_sdiff.1 shared).1 (fun h => (mem_sdiff.1 shared).2 (mem_biUnion.2 ⟨e,listed,h⟩))
    start.nb regular marked order Y f req straight
  exact ⟨U,live,by simpa only [earlyArms,earlyLinks,early,singleton_biUnion] using read⟩

end Seven.LegCut
