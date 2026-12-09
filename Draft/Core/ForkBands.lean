module

public import Draft.Core.ForkLocalPositions
public import Draft.Core.FullOpenCases

@[expose] public section

/-! # Separating the private local runs from each persistent contact -/

namespace Seven.LegCut

open Finset PathWord

def HalfDraw (L : (ℕ → Colour) → ℕ → Colours) (path : List (ℕ × Bool)) (M : Finset LegMove)
    (base : ℕ → Colour) (x : Colour) : Prop :=
  ∃ g : ℕ → Colour, (∀ z, z ∉ earlyArms M → g z=base z) ∧ QMap (earlyLinks M) g ∧
    x ∈ OpenWord.front (L g) path univ

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel
local notation "L" => leftRuns (T:=T) C
local notation "R" => rightRuns (T:=T) C

include ctx d clean in
theorem local_run_cases {D b : ℕ} (range : sel.range=.fork D b) {m : LegMove} (hm : m ∈ C.openRuns) :
    m ∈ L b ∨ m ∈ R b ∨ Spans sel m := by
  rcases fork_split T ctx d clean C range hm with a | a | a
  exacts [Or.inl (mem_filter.2 ⟨hm,a.2⟩),Or.inr (Or.inl (mem_filter.2 ⟨hm,a.1⟩)),Or.inr (Or.inr a)]

theorem band_disjoint (b : ℕ) : Disjoint (L b) (R b) := disjoint_left.2 (by
  intro m left right
  have low := (mem_filter.1 right).2
  have high := (mem_filter.1 left).2
  have pair : lowSite sel m ≤ highSite sel m := (min_le_left ..).trans (le_max_left ..)
  omega)

theorem bands_private {E F : Finset LegMove} (first : E ⊆ C.openRuns) (last : F ⊆ C.openRuns)
    (apart : Disjoint E F) : Disjoint (earlyArms E) (earlyArms F) := disjoint_left.2 (by
  intro z x y
  obtain ⟨m,hm,a⟩ := mem_biUnion.1 x
  obtain ⟨p,hp,b⟩ := mem_biUnion.1 y
  have eq := T.family.private_arms _ (mem_filter.1 (first hm)).1 _ (mem_filter.1 (last hp)).1 _ a b
  exact disjoint_left.1 apart hm (eq.symm ▸ hp))

theorem band_links_stable {E F : Finset LegMove} (first : E ⊆ C.openRuns) (last : F ⊆ C.openRuns)
    (apart : Disjoint E F) {f g : ℕ → Colour} (agree : ∀ a, a ∉ earlyArms F → g a=f a) (maps : QMap (earlyLinks E) f) :
    QMap (earlyLinks E) g := by
  have dis := bands_private T C first last apart
  have right := early_in T C last
  intro edge h
  obtain ⟨m,member,hit⟩ := mem_biUnion.1 h
  have valid := T.family.valid _ (mem_filter.1 (first member)).1
  have both := (chain_maps m f).1 (fun e he => maps e (mem_biUnion.2 ⟨m,member,he⟩))
  have shore {z : ℕ} (outside : z ∉ sites sel ∪ arms sel) : g z=f z :=
    agree z (fun h => outside (mem_union_right _ (mem_sdiff.1 (right h)).1))
  have arm {z : ℕ} (inM : z ∈ m.arms) : g z=f z :=
    agree z (fun h => disjoint_left.1 dis (mem_biUnion.2 ⟨m,member,inM⟩) h)
  apply (chain_maps m g).2 _ edge hit
  have atFirst : g m.first=f m.first := arm (m.kept_arm true)
  have atLast : g m.last=f m.last := arm (m.kept_arm false)
  rw [shore valid.leftOut,shore valid.rightOut,atFirst,atLast]
  exact both

include ctx d clean in
theorem short_prefix_clear (b : ℕ) {i z : ℕ} (hi : i<b) (bound : b ≤ sel.extent) (hz : z ∈ earlyArms (R b)) :
    ¬ Nb G z (v i) := by
  rintro edge
  obtain ⟨e,he,arm⟩ := mem_biUnion.1 hz
  obtain ⟨mem,low⟩ := mem_filter.1 he
  have stop := run_incidence T ctx d clean C (i:=i) (by omega) mem arm edge
  have cmp : lowSite sel e ≤ highSite sel e := (min_le_left ..).trans (le_max_left ..)
  omega

include ctx d clean in
theorem fork_spanning_unique {n D b : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (range : sel.range=.fork D b) {e m t : LegMove}
    (localRun : e ∈ C.openRuns) (short : ¬Spans sel e) (first : m ∈ C.openRuns) (left : Spans sel m)
    (last : t ∈ C.openRuns) (right : Spans sel t) : m=t := by
  by_contra different
  have em : e≠m := fun eq => short (eq.symm ▸ left)
  have et : e≠t := fun eq => short (eq.symm ▸ right)
  let F : Finset LegMove := {e,m,t}
  have size : F.card=3 := by simp [F,em,et,different]
  have subset : F ⊆ C.openRuns := by
    intro l hl
    rcases (show l=e ∨ l=m ∨ l=t by simpa only [F,mem_insert,mem_singleton] using hl) with rfl | rfl | rfl
    exacts [localRun,first,last]
  have atEnd (i : ℕ) (side : i=0 ∨ i=sel.extent) (atE : pos sel e.firstSite=i ∨ pos sel e.lastSite=i) : False := by
    have hi : i ≤ sel.extent := side.elim (fun h => h ▸ Nat.zero_le _) (fun h => h ▸ le_rfl)
    have cap := incident_capacity T ctx C hi subset (fun l hl => by
      rcases (show l=e ∨ l=m ∨ l=t by simpa only [F,mem_insert,mem_singleton] using hl) with rfl | rfl | rfl
      · exact atE
      · rcases left with h | h <;> rcases side with rfl | rfl <;> first | exact Or.inl h.1 | exact Or.inr h.2
      · rcases right with h | h <;> rcases side with rfl | rfl <;> first | exact Or.inl h.1 | exact Or.inr h.2)
      (fun a ha => by
        obtain ⟨_,_,_,_,l,r,_,_,_⟩ := shared_ports (T:=T) (ctx:=ctx) (d:=d) (clean:=clean) (C:=C) failure S ends ha
        exact side.elim (fun h => h.symm ▸ l.nb) (fun h => h.symm ▸ r.nb))
    omega
  have extent := fork_extent range
  rcases fork_split T ctx d clean C range localRun with l | r | sp
  · exact atEnd 0 (Or.inl rfl) ((site_order sel e).elim (fun h => Or.inl (h.1.trans l.1)) (fun h => Or.inr (h.2.trans l.1)))
  · exact atEnd D (Or.inr extent.symm) ((site_order sel e).elim (fun h => Or.inr (h.2.trans r.2)) (fun h => Or.inl (h.1.trans r.2)))
  · exact short sp

include ctx d clean in
theorem open_leaf_sources {D b z : ℕ} (range : sel.range=.fork D b) (hz : z ∈ C.openVariables) :
    (Nb G z (v 0) → z ∈ earlyArms (L b) ∨ z ∈ C.sharedVariables ∨ ∃ m ∈ C.openRuns, Spans sel m ∧ z ∈ m.arms) ∧
    (Nb G z (v sel.extent) → z ∈ earlyArms (R b) ∨ z ∈ C.sharedVariables ∨ ∃ m ∈ C.openRuns, Spans sel m ∧ z ∈ m.arms) := by
  have extent := fork_extent range
  have room := fork_indices range
  rcases mem_union.1 (C.open_partition ▸ hz) with shared | runs
  · exact ⟨fun _ => Or.inr (Or.inl shared),fun _ => Or.inr (Or.inl shared)⟩
  obtain ⟨m,hm,arm⟩ := mem_biUnion.1 runs
  have span (h : Spans sel m) : ∃ t ∈ C.openRuns, Spans sel t ∧ z ∈ t.arms := ⟨m,hm,h,arm⟩
  constructor
  · intro nb
    have near := run_incidence T ctx d clean C (Nat.zero_le _) hm arm nb
    rcases fork_split T ctx d clean C range hm with low | high | s
    · exact Or.inl (mem_biUnion.2 ⟨m,mem_filter.2 ⟨hm,low.2⟩,arm⟩)
    · omega
    · exact Or.inr (Or.inr (span s))
  · intro nb
    have near := run_incidence T ctx d clean C (i:=sel.extent) le_rfl hm arm nb
    rcases fork_split T ctx d clean C range hm with low | high | s
    · omega
    · exact Or.inl (mem_biUnion.2 ⟨m,mem_filter.2 ⟨hm,high.1⟩,arm⟩)
    · exact Or.inr (Or.inr (span s))

end Seven.LegCut
