module

public import Draft.Core.LegRunIndex
public import Draft.Core.RunOrderChoice
public import Draft.Core.MoveCatalog

@[expose] public section

/-!
# The deleted sites and arm vertices in each selected reduction

A full reduction marks all visible arms. A left truncation deletes through
its final site, marks the arms strictly before its first site and adds both
arms of its distinguished run. A right truncation is the reversed choice.
-/

namespace Seven

open Finset

namespace RunIndex.Selection

variable {ι : Type*} {P : RunIndex ι}

def deleteSite (s : P.Selection) (i : ℕ) : Prop :=
  match s with
  | .full _ => True
  | .left e _ => i ≤ P.hi e
  | .right e _ => P.lo e ≤ i

def baseSite (s : P.Selection) (i : ℕ) : Prop :=
  match s with
  | .full _ => True
  | .left e _ => i < P.lo e
  | .right e _ => P.hi e < i

def anchor (s : P.Selection) : Option ι :=
  match s with
  | .full _ => none
  | .left e _ | .right e _ => some e

theorem base_deleted (s : P.Selection) {i : ℕ} (h : s.baseSite i) : s.deleteSite i := by
  cases s with
  | full => trivial
  | left e spec => exact (show i < P.lo e from h).trans_le (P.ordered e spec.member).le |>.le
  | right e spec => exact ((P.ordered e spec.member).trans (show P.hi e < i from h)).le

theorem anchor_spec (s : P.Selection) {e : ι} (same : s.anchor = some e) :
    e ∈ P.runs ∧ s.deleteSite (P.lo e) ∧ s.deleteSite (P.hi e) := by
  cases s with
  | full => contradiction
  | left x spec =>
    obtain rfl := Option.some.inj same
    exact ⟨spec.member,(P.ordered x spec.member).le,le_rfl⟩
  | right x spec =>
    obtain rfl := Option.some.inj same
    exact ⟨spec.member,le_rfl,(P.ordered x spec.member).le⟩

end RunIndex.Selection

namespace LegCut

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {branch : Option (ℕ × ℕ)}
  {legs : TreeLegs G K u w mid branch} {girth : Girth5 G}

local notation "N" => u :: (mid ++ [w])
local notation "P" => legs.runIndex girth

noncomputable def sites (sel : (P).Selection) : Finset ℕ := by
  classical
  exact (N).toFinset.filter (fun z => sel.deleteSite ((N).idxOf z))

noncomputable def arms (sel : (P).Selection) : Finset ℕ := by
  classical
  exact (legArms G K N).filter fun a => (∃ z ∈ N, sel.baseSite ((N).idxOf z) ∧ Nb G a z) ∨
    ∃ e, sel.anchor = some e ∧ (a=e.1 ∨ a=e.2)

theorem mem_sites (sel : (P).Selection) (z : ℕ) : z ∈ sites sel ↔ z ∈ N ∧ sel.deleteSite ((N).idxOf z) := by
  classical
  simp only [sites,mem_filter,List.mem_toFinset]

theorem mem_arms (sel : (P).Selection) (a : ℕ) : a ∈ arms sel ↔ a ∈ legArms G K N ∧
    ((∃ z ∈ N, sel.baseSite ((N).idxOf z) ∧ Nb G a z) ∨ ∃ e, sel.anchor = some e ∧ (a=e.1 ∨ a=e.2)) := by
  classical
  exact mem_filter

private theorem anchor_sites (sel : (P).Selection) {e : ℕ × ℕ} (atAnchor : sel.anchor=some e) :
    armOwner G N e.1 ∈ sites sel ∧ armOwner G N e.2 ∈ sites sel := by
  obtain ⟨mem,low,high⟩ := sel.anchor_spec atAnchor
  obtain ⟨_,ha,hb⟩ := mem_filter.1 (show e ∈ legPairs G K N from mem)
  have left := (armOwner_spec ha).1
  have right := (armOwner_spec hb).1
  apply And.intro ((mem_sites sel _).2 ⟨left,?_⟩) ((mem_sites sel _).2 ⟨right,?_⟩)
  all_goals
    change sel.deleteSite (armPosition G N _) 
    change sel.deleteSite (min (armPosition G N e.1) (armPosition G N e.2)) at low
    change sel.deleteSite (max (armPosition G N e.1) (armPosition G N e.2)) at high
    rcases le_total (armPosition G N e.1) (armPosition G N e.2) with ordered | ordered
    · rw [min_eq_left ordered] at low
      rw [max_eq_right ordered] at high
      assumption
    · rw [min_eq_right ordered] at low
      rw [max_eq_left ordered] at high
      assumption

/-- The actual selected deletion is an arm zone; every deleted arm touches
a deleted site, including both arms of the distinguished run. -/
theorem zone (sel : (P).Selection) : ArmZone G K (sites sel) (arms sel) := by
  refine ⟨fun z hz => legs.route.inside _ ((mem_sites sel _).1 hz).1,
    fun a ha => (mem_legArms.1 ((mem_arms sel a).1 ha).1).1,?_⟩
  intro a ha
  obtain ⟨visible,⟨z,hz,base,edge⟩ | ⟨e,anchor,h⟩⟩ := (mem_arms sel a).1 ha
  · exact ⟨z,(mem_sites sel _).2 ⟨hz,sel.base_deleted base⟩,edge⟩
  · have owners := anchor_sites sel anchor
    have contact := (armOwner_spec visible).2
    rcases h with rfl | rfl
    · exact ⟨_,owners.1,contact⟩
    · exact ⟨_,owners.2,contact⟩

/-- The canonical catalogue of all ordinary and run marks in a selected reduction. -/
noncomputable def catalog (sel : (P).Selection) (ctx : TreeContext G K) (sub : Subcubic G) (clean : NoGoodRun G K) :
    MoveCatalog G K (sites sel) (arms sel) := (zone sel).catalog ctx sub girth clean

end LegCut
end Seven
