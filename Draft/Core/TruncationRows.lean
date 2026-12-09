module

public import Draft.Core.OneEarlierRun
public import Draft.Core.SharedEarlierRun
public import Draft.Core.DoubleEarlierRun
public import Draft.Core.LongWordRows

@[expose] public section

/-! # All physical truncation words, including both earlier-run histories -/

variable {scalarRows : Seven.OneOpen.State → ℕ} {fixedRows : Bool → Seven.OneOpen.Front → Prop}

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "R" => reduction T ctx d clean hK oH dH same

theorem truncated_earlier_physical [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] [OneOpen.Truncated.EndRows fixedRows] (ok : (R).Admissible ps) {n : ℕ} (failure : CoreFailure n G)
    (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase) {k l : ℕ} (range : sel.range=.truncation k l)
    {starter : LegMove} (active : starter ∈ C.openRuns) (atZero : lowSite sel starter=0)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) : (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  obtain ⟨m,run,low,high,gap,all⟩ := truncation_runs T ctx d clean hK oH dH same C ok range
  let E := C.openRuns.erase m
  have before (e : LegMove) (he : e ∈ E) : lowSite sel e=0 ∧ highSite sel e<k :=
    (all e (mem_erase.1 he).2).resolve_left (mem_erase.1 he).1
  have cap := incident_capacity T ctx C (i:=0) (Nat.zero_le _) (M:=E) (erase_subset ..) (fun e he => by
    obtain ⟨zero,_⟩ := before e he
    exact (site_order sel e).elim (fun p => Or.inl (p.1.trans zero)) (fun p => Or.inr (p.2.trans zero))) (fun a ha => by
      obtain ⟨_,_,_,_,left,_,_,_,_⟩ := shared_ports (T:=T) (ctx:=ctx) (d:=d) (clean:=clean) (C:=C) failure S ends ha
      exact left.nb)
  have positive := (sel.anchor_start range).1
  have many : E.Nonempty := ⟨starter,mem_erase.2 ⟨fun eq => by have eq' := atZero.symm.trans ((congrArg (lowSite sel) eq).trans low); omega,active⟩⟩
  have someE := card_pos.2 many
  by_cases tiny : E.card=1
  · obtain ⟨e,only⟩ := card_eq_one.1 tiny
    obtain ⟨start,finish⟩ := before e (only.symm ▸ mem_singleton_self _)
    by_cases shared : C.sharedVariables.Nonempty
    · obtain ⟨D,belongs⟩ := shared
      exact shared_earlier_run T ctx d clean hK oH dH same C ok failure S ends range belongs run low high only start finish order
    · exact one_earlier_run T ctx d clean hK oH dH same C ok failure S ends range (not_nonempty_iff_eq_empty.1 shared)
        run low high only start finish order
  have two : E.card=2 := by omega
  have none : C.sharedVariables=∅ := card_eq_zero.1 (by omega)
  obtain ⟨e,b,diff,both⟩ := card_eq_two.1 two
  have eE : e ∈ E := both.symm ▸ mem_insert_self ..
  have bE : b ∈ E := both.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have eIn := (mem_erase.1 eE).2
  have bIn := (mem_erase.1 bE).2
  have close (p : LegMove) : pos sel p.firstSite=highSite sel p ∨ pos sel p.lastSite=highSite sel p :=
    (site_order sel p).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
  have diffPos : highSite sel e≠highSite sel b := by
    intro eq
    have room := sel.extent_le
    have upper := sel.truncation_extent range
    have endI := (before e eE).2
    have nonzero := separated_indices T ctx C eIn
    exact diff (one_incident_run T ctx (mem_filter.1 eIn).1 (mem_filter.1 bIn).1
      (i:=highSite sel e) (by omega) (by omega) (close e) (eq.symm ▸ close b))
  rcases lt_or_gt_of_ne diffPos with lt | gt
  · exact two_earlier_runs T ctx d clean hK oH dH same C ok failure S ends range none run low high both diff lt before order
  · exact two_earlier_runs T ctx d clean hK oH dH same C ok failure S ends range none run low high
      (both.trans (pair_comm ..)) diff.symm gt before order

theorem physical_word_rows_of_fork [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] [OneOpen.Truncated.EndRows fixedRows] {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    (fork : ∀ {ps : List ArcPin} (_ : (R).Admissible ps) (modes : T.family.Choices ps) {D b : ℕ}, sel.range=.fork D b →
      ∀ e ∈ modes.openRuns, ¬Spans sel e → ∀ {xs : List ℕ} {last}, xs++[last]=nodes sel →
      (modes.word (zone sel) ctx.oriented xs last).FrontCertificate) :
    AllWordRows T ctx d clean hK oH dH same :=
  physical_word_rows_of_sides T ctx d clean hK oH dH same failure S ends fork
    (fun {_} ok modes {_ _} range _ he zero {_ _} order => truncated_earlier_physical T ctx d clean hK oH dH same modes ok
      failure S ends range he zero order)

end Seven.LegCut
