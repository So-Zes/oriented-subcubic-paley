module

public import Draft.Core.SpanningArms

@[expose] public section

/-! # The four possible open-variable sets on a full unbranched path

At most two physical run arms fit at the active leaf. A shared arm
excludes every spanning run. The resulting alternatives identify the
actual vertex names of all open variables of the word.
-/

namespace Seven.LegCut

open Finset PathWord

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel

include ctx d clean in
theorem shared_unique {n : ℕ} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    {a b : ℕ} (ha : a ∈ C.sharedVariables) (hb : b ∈ C.sharedVariables) : a=b := by
  obtain ⟨_,_,_,pa,_,_,_⟩ := shared_ports (T:=T) (ctx:=ctx) (d:=d) (clean:=clean) (C:=C) h s ends ha
  obtain ⟨_,_,_,pb,_,_,_⟩ := shared_ports (T:=T) (ctx:=ctx) (d:=d) (clean:=clean) (C:=C) h s ends hb
  exact unique_shared ctx (extent_pos sel) pa.nb₁ pa.nb₂ pb.nb₁ pb.nb₂

include ctx in
theorem spanning_capacity (every : ∀ m ∈ C.openRuns, Spans sel m) : C.openRuns.card≤2 := by
  classical
  let first (m : LegMove) := decide (pos sel m.firstSite=0)
  let φ (m : LegMove) := m.keep (first m)
  have within (m : LegMove) (hm : m ∈ C.openRuns) : φ m ∈ siteArms G (arms sel) (v 0) := by
    have active : m ∈ T.family.moves := (mem_filter.1 hm).1
    have ends := every m hm
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩
    · have atSite := (kept_at T active true).1
      change m.first ∈ siteArms G (arms sel) (v (pos sel m.firstSite)) at atSite
      rw [a] at atSite
      simpa [φ,first,LegMove.keep,a] using atSite
    · have atSite := (kept_at T active false).1
      change m.last ∈ siteArms G (arms sel) (v (pos sel m.lastSite)) at atSite
      rw [b] at atSite
      have nz : pos sel m.firstSite≠0 := by have positive := extent_pos sel; omega
      simpa [φ,first,LegMove.keep,nz] using atSite
  have one : Set.InjOn φ ↑C.openRuns := (T.family.keep_inj first).mono (fun _ hm => (mem_filter.1 hm).1)
  exact (card_le_card_of_injOn φ within one).trans (two_slots sel ctx (Nat.zero_le _))

include ctx d clean in
theorem full_run_capacity {D : ℕ} (path : sel.range=.fullPath D) : C.openRuns.card≤2 :=
  spanning_capacity T ctx C (fun _ hm => full_spans T ctx d clean C path hm)

include ctx d clean in
theorem spanning_cases {n : ℕ} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    (every : ∀ m ∈ C.openRuns, Spans sel m) :
    C.openVariables=∅ ∨ (∃ a ∈ C.sharedVariables, C.openVariables={a}) ∨
    (∃ m ∈ C.openRuns, C.openVariables=m.arms) ∨
    (∃ m ∈ C.openRuns, ∃ t ∈ C.openRuns, m≠t ∧ C.openVariables=m.arms∪t.arms) := by
  classical
  have partition := C.open_partition
  by_cases shared : C.sharedVariables.Nonempty
  · obtain ⟨a,ha⟩ := shared
    have only : C.sharedVariables={a} := Finset.eq_singleton_iff_unique_mem.2
      ⟨ha,fun b hb => shared_unique T ctx d clean C h s ends hb ha⟩
    have none : C.openRuns=∅ := eq_empty_iff_forall_notMem.2 fun m hm =>
      shared_no_span T ctx d clean C h s ends ha hm (every m hm)
    exact Or.inr (Or.inl ⟨a,ha,by simpa only [only,none,biUnion_empty,union_empty] using partition⟩)
  · have none := not_nonempty_iff_eq_empty.1 shared
    rw [none,empty_union] at partition
    have cap := spanning_capacity T ctx C every
    by_cases empty : C.openRuns=∅
    · exact Or.inl (by simpa only [empty,biUnion_empty] using partition)
    have pos := card_pos.2 (nonempty_iff_ne_empty.2 empty)
    by_cases single : C.openRuns.card=1
    · obtain ⟨m,one⟩ := card_eq_one.1 single
      refine Or.inr (Or.inr (Or.inl ⟨m,by rw [one]; exact mem_singleton_self _,?_⟩))
      simpa only [one,singleton_biUnion] using partition
    · obtain ⟨m,t,ne,two⟩ := card_eq_two.1 (show C.openRuns.card=2 by omega)
      refine Or.inr (Or.inr (Or.inr ⟨m,by rw [two]; simp,t,by rw [two]; simp,ne,?_⟩))
      simpa only [two,biUnion_insert,singleton_biUnion] using partition

include ctx d clean in
theorem full_open_cases {n D : ℕ} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    (path : sel.range=.fullPath D) :
    C.openVariables=∅ ∨ (∃ a ∈ C.sharedVariables, C.openVariables={a}) ∨
    (∃ m ∈ C.openRuns, C.openVariables=m.arms) ∨
    (∃ m ∈ C.openRuns, ∃ t ∈ C.openRuns, m≠t ∧ C.openVariables=m.arms∪t.arms) :=
  spanning_cases T ctx d clean C h s ends (fun _ hm => full_spans T ctx d clean C path hm)

end Seven.LegCut
