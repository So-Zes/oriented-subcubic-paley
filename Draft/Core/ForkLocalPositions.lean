module

public import Draft.Core.ForkContacts
public import Draft.Core.LeafRunGroups

@[expose] public section

/-! # The physical runs strictly on either side of a fork -/

namespace Seven.LegCut

open Finset PathWord

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel

noncomputable def leftRuns (b : ℕ) := C.openRuns.filter fun e => highSite sel e<b
noncomputable def rightRuns (b : ℕ) := C.openRuns.filter fun e => b<lowSite sel e

theorem fork_extent {D b : ℕ} (range : sel.range=.fork D b) : sel.extent=D := by
  obtain ⟨target,_,_,_⟩ := fork_indices range
  cases sel with
  | full => exact target.symm
  | left | right => contradiction

theorem spans_iff {e : LegMove} : Spans sel e ↔ lowSite sel e=0 ∧ highSite sel e=sel.extent := by
  unfold Spans lowSite highSite
  omega

include ctx d clean in
theorem fork_split {D b : ℕ} (range : sel.range=.fork D b) {e : LegMove} (run : e ∈ C.openRuns) :
    (lowSite sel e=0 ∧ highSite sel e<b) ∨ (b<lowSite sel e ∧ highSite sel e=D) ∨ Spans sel e := by
  have shape := run_shape T ctx d clean (mem_filter.1 run).1 (mem_filter.1 run).2.1
  rw [range] at shape
  rcases shape with left | right | span
  exacts [Or.inl left,Or.inr (Or.inl right),Or.inr (Or.inr (spans_iff.2 ⟨span.1,(fork_extent range).symm ▸ span.2⟩))]

include ctx d clean in
theorem left_starts {D b : ℕ} (range : sel.range=.fork D b) {e : LegMove} (inside : e ∈ leftRuns (T:=T) C b) :
    lowSite sel e=0 ∧ highSite sel e<b := by
  obtain ⟨run,hi⟩ := mem_filter.1 inside
  have total := fork_extent range
  have bounds := fork_indices range
  have order := separated_indices T ctx C run
  rcases fork_split T ctx d clean C range run with left | right | span
  · exact left
  · omega
  · exact ⟨(spans_iff.1 span).1,hi⟩

include ctx d clean in
theorem left_capacity {D b : ℕ} (range : sel.range=.fork D b) {B : Finset ℕ}
    (extra : ∀ a ∈ B, a ∈ C.openVariables ∧ Nb G a (v 0)) (off : Disjoint B (earlyArms (leftRuns (T:=T) C b))) :
    (leftRuns (T:=T) C b).card+B.card≤2 := by
  classical
  let E := leftRuns (T:=T) C b
  let keep (m : LegMove) := decide (pos sel m.firstSite=0)
  let φ (m : LegMove) := m.keep (keep m)
  have inF {m : LegMove} (hm : m ∈ E) : m ∈ T.family.moves := (mem_filter.1 (mem_filter.1 hm).1).1
  have included (m : LegMove) (hm : m ∈ E) : φ m ∈ siteArms G (arms sel) (v 0) := by
    have start := (left_starts T ctx d clean C range hm).1
    have either := (site_order sel m).elim (fun h => Or.inl (h.1.trans start)) (fun h => Or.inr (h.2.trans start))
    by_cases same : pos sel m.firstSite=0
    · have place := (kept_at T (inF hm) true).1
      change m.first ∈ siteArms G (arms sel) (v (pos sel m.firstSite)) at place
      simpa only [φ,keep,same,decide_true,LegMove.keep,ite_true] using same ▸ place
    · have last := either.resolve_left same
      have place := (kept_at T (inF hm) false).1
      change m.last ∈ siteArms G (arms sel) (v (pos sel m.lastSite)) at place
      simpa only [φ,keep,decide_eq_false same,LegMove.keep,Bool.false_eq_true,ite_false] using last ▸ place
  have inj : Set.InjOn φ ↑E := (T.family.keep_inj keep).mono (fun _ h => inF h)
  have dis : Disjoint (E.image φ) B := disjoint_left.2 (by
    rintro z hz zb
    obtain ⟨m,hm,rfl⟩ := mem_image.1 hz
    exact disjoint_left.1 off zb (mem_biUnion.2 ⟨m,hm,m.kept_arm _⟩))
  have fit : E.image φ∪B ⊆ siteArms G (arms sel) (v 0) := by
    intro a ha
    rcases mem_union.1 ha with one | two
    · obtain ⟨m,hm,rfl⟩ := mem_image.1 one
      exact included m hm
    · obtain ⟨active,neighbour⟩ := extra a two
      exact mem_filter.2 ⟨(mem_sdiff.1 active).1,neighbour.symm⟩
  have count := (card_le_card fit).trans (two_slots sel ctx (Nat.zero_le _))
  rwa [card_union_of_disjoint dis,card_image_of_injOn inj] at count

end Seven.LegCut
