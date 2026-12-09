module

public import Draft.Core.ForkClosedSide
public import Draft.Core.RetainedLeafArm

@[expose] public section

/-! # The three colours of a persistent arm at a forked leg -/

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
local notation "bond" => RouteIndex.bond G v

theorem open_fork_half [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] (ok : (R).Admissible ps) {n D b a : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (range : sel.range=.fork D b)
    (opened : a ∈ C.openVariables) (near : Nb G a (v 0)) (clear : a ∉ earlyArms (leftRuns (T:=T) C b))
    (root : ∀ z ∈ C.openVariables, Nb G z (v 0) → z=a ∨ z ∈ earlyArms (leftRuns (T:=T) C b))
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) (Y : ColourChange) (f : ℕ → Colour)
    (req : QMap C.conditions f) (straight : Y.sign (dir G a (v 0))=true) :
    let W := Y.word (C.word (zone sel) ctx.oriented xs last)
    ∃ U, OneOpen.Covered (Y.sign (bond (b-1))) false U ∧
      W.IndexedDraw (Y.labels ∘ f) (earlyArms (leftRuns (T:=T) C b)) (Y.graph (earlyLinks (leftRuns (T:=T) C b))) b a U := by
  let E := leftRuns (T:=T) C b
  have extent := fork_extent range
  obtain ⟨_,positive,hi,_⟩ := fork_indices range
  have bound : b ≤ sel.extent := by omega
  have regular {i : ℕ} (lo : 0 < i) (up : i < b) := before_fork T ctx d clean C failure S ends range lo up
  let marked := final_fork_mark T ctx d clean hK oH dH same C ok failure S ends range
  have cap := left_capacity T ctx d clean C range (B:={a}) (by simpa only [mem_singleton,forall_eq] using And.intro opened near)
    (disjoint_singleton_left.2 clear)
  simp only [card_singleton] at cap
  change E.card+1 ≤ 2 at cap
  by_cases empty : E=∅
  · have none (i : ℕ) : ∀ e ∈ E, i≠highSite sel e := by simp [empty]
    have only (z : ℕ) (hz : z ∈ C.openVariables) (edge : Nb G z (v 0)) : z=a := by
      rcases root z hz edge with eq | arm
      · exact eq
      · simp only [earlyArms,show leftRuns (T:=T) C b=∅ from empty,biUnion_empty,notMem_empty] at arm
    have leaf := left_end_mark T ctx d clean hK oH dH same C ok range opened near only
    obtain ⟨U,state,read⟩ := one_before_cut T ctx d clean hK oH dH same C ok order Y f req positive bound
      opened leaf straight (fun i lo up => regular lo up (none i)) (fun h z atZ => marked h (none _) atZ)
    refine ⟨U,state,fun j x hx base agree fixed => ⟨base,fun _ _ => rfl,?_,read base agree j fixed hx⟩⟩
    have emptyLinks : earlyLinks E=∅ := by simp [earlyLinks,empty]
    rw [emptyLinks]
    exact Y.of_changed_links (fun e he => (notMem_empty _ he).elim)
  obtain ⟨m,only⟩ := card_eq_one.1 (show E.card=1 by have := card_pos.2 (nonempty_iff_ne_empty.2 empty); omega)
  have mIn : m ∈ E := only.symm ▸ mem_singleton_self _
  obtain ⟨zero,early⟩ := left_starts T ctx d clean C range mIn
  have run := (mem_filter.1 mIn).1
  have pos := separated_indices T ctx C run
  rw [zero] at pos
  obtain ⟨F⟩ := leaf_frame T ctx d clean C run zero
  have outside : a ∉ m.arms := fun hm => clear (mem_biUnion.2 ⟨m,mIn,hm⟩)
  have otherSites {i : ℕ} (diff : i≠highSite sel m) : ∀ t ∈ E, i≠highSite sel t := by
    intro t ht
    have key : t=m := mem_singleton.1 (only ▸ ht)
    subst t
    exact diff
  obtain ⟨U,state,draw⟩ := retained_after_short T ctx d clean hK oH dH same C ok (by omega) early bound
    run F opened outside near (fun i lo hi diff => regular lo hi (otherSites diff))
    (fun far z atZ => marked (by omega) (otherSites (by omega)) atZ) order Y f req straight
  exact ⟨U,state,by simpa only [earlyArms,earlyLinks,show leftRuns (T:=T) C b={m} from only,singleton_biUnion] using draw⟩

end Seven.LegCut
