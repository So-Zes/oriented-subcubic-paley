module

public import Draft.Core.TwoSpanningPhysical
public import Draft.Core.SingleTruncation
public import Draft.Core.SingleSharedTruncation

@[expose] public section

/-! # Reducing the full path extension to cuts with a short run at a leaf -/

variable {scalarRows : Seven.OneOpen.State → ℕ} {fixedRows : Bool → Seven.OneOpen.Front → Prop}

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph)
local notation "R" => reduction T ctx d clean hK oH dH same
/-- A cut word extends for every legal assignment of ordinary, converted and open moves. -/
def AllWordRows : Prop :=
  ∀ (ps : List ArcPin), (R).Admissible ps → ∀ C : T.family.Choices ps,
    ∃ xs last, TreeRoute G K (xs ++ [last]) ∧ (xs ++ [last]).toFinset=sites sel ∧
      (C.word (zone sel) ctx.oriented xs last).FrontCertificate

theorem lone_run_rows [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] [OneOpen.Truncated.EndRows fixedRows] {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    {ps : List ArcPin} (C : T.family.Choices ps) (ok : (R).Admissible ps) {k l : ℕ}
    (range : sel.range=.truncation k l) (none : ∀ e ∈ C.openRuns, lowSite sel e≠0)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) : (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  obtain ⟨m,run,low,high,_,all⟩ := truncation_runs T ctx d clean hK oH dH same C ok range
  have only : C.openRuns={m} := eq_singleton_iff_unique_mem.2 ⟨run,fun e he =>
    (all e he).resolve_right (fun h => none e he h.1)⟩
  by_cases shared : C.sharedVariables.Nonempty
  · obtain ⟨a,dArm⟩ := shared
    exact single_shared_truncation T ctx d clean hK oH dH same C ok failure S ends range only low high dArm order
  · have cover := C.open_partition
    rw [not_nonempty_iff_eq_empty.1 shared,empty_union,only,singleton_biUnion] at cover
    exact isolated_truncation T ctx d clean hK oH dH same C ok failure S ends range run low high cover order

theorem physical_word_rows_of_sides [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] [OneOpen.Truncated.EndRows fixedRows] {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    (fork : ∀ {ps : List ArcPin} (_ : (R).Admissible ps) (C : T.family.Choices ps) {D b : ℕ}, sel.range=.fork D b →
      ∀ e ∈ C.openRuns, ¬Spans sel e → ∀ {xs : List ℕ} {last}, xs++[last]=nodes sel →
      (C.word (zone sel) ctx.oriented xs last).FrontCertificate)
    (truncated : ∀ {ps : List ArcPin} (_ : (R).Admissible ps) (C : T.family.Choices ps) {k l : ℕ}, sel.range=.truncation k l →
      ∀ e ∈ C.openRuns, lowSite sel e=0 → ∀ {xs : List ℕ} {last}, xs++[last]=nodes sel →
      (C.word (zone sel) ctx.oriented xs last).FrontCertificate) :
    AllWordRows T ctx d clean hK oH dH same := by
  intro ps ok C
  let xs := (nodes sel).dropLast
  let last := (nodes sel).getLast (nodes_ne_nil sel)
  have order : xs++[last]=nodes sel := List.dropLast_append_getLast (nodes_ne_nil sel)
  refine ⟨xs,last,order.symm ▸ node_route sel ctx,by rw [order,nodes_sites],?_⟩
  cases shape : sel.range with
  | fullPath D => exact unbranched_physical T ctx d clean hK oH dH same C failure S ends ok shape order
  | fork D b =>
    by_cases all : ∀ e ∈ C.openRuns, Spans sel e
    · have full : sel.Entire := by intro k l h; rw [shape] at h; contradiction
      exact all_spanning_physical T ctx d clean hK oH dH same C failure S ends ok full all order
    · push Not at all
      obtain ⟨e,he,h⟩ := all
      exact fork ok C shape e he h order
  | truncation k l =>
    by_cases no : ∀ e ∈ C.openRuns, lowSite sel e≠0
    · exact lone_run_rows T ctx d clean hK oH dH same failure S ends C ok shape no order
    · push Not at no
      obtain ⟨e,he,h⟩ := no
      exact truncated ok C shape e he h order

end Seven.LegCut
