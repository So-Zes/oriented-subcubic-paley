module

public import Draft.Core.SmoothFamily
public import Draft.Core.WordColours
public import Draft.Parts.Arcs.Patch

@[expose] public section

/-!
# Restore the single marked arms of a path

After the path labels have been chosen, each arm can be restored separately.
Both exterior endpoints of a mark keep their colours. Several arms may use
the same exterior endpoint, including a retained arm of a converted run.
-/

namespace Seven.PathWord

open Finset

/-- The arms still marked in H″. The owner is the path vertex incident to
the arm. Its two other edges are the original directed path of the mark. -/
structure MarkedArms (G H : Finset (ℕ × ℕ)) (sites arms : Finset ℕ) where
  family : SmoothFamily G (sites ∪ arms)
  arm_eq : family.arms = arms
  apart : Disjoint sites arms
  owner : ℕ → ℕ
  owner_mem : ∀ a ∈ arms, owner a ∈ sites
  star : ∀ a ∈ arms, Star G a (owner a) (family.left a) (family.right a)
  reversed : ∀ a ∈ arms, family.edge a ∈ H
  exterior : Disjoint (supp H) (sites ∪ arms)

namespace MarkedArms

variable {G H : Finset (ℕ × ℕ)} {sites arms : Finset ℕ} (P : MarkedArms G H sites arms)

def palette (f : ℕ → Colour) (a : ℕ) : Colours :=
  mark (f (P.family.left a)) (f (P.family.right a)) (dir G a (P.owner a))

theorem palette_card {f : ℕ → Colour} (hf : QMap H f) {a : ℕ} (ha : a ∈ arms) :
    (P.palette f a).card = 5 :=
  mark_card _ (hf _ (P.reversed a ha))

/-- Assign new colours on the path and retain the given exterior labels. -/
def onSites (sites : Finset ℕ) (f k : ℕ → Colour) (i : ℕ) : Colour :=
  if i ∈ sites then k i else f i

/-- Restore all marked arms simultaneously with their old arcs. A word
colouring checks the skeleton without these arms and one palette at the
site of each arm. -/
theorem restore (o : Oriented G) (f k : ℕ → Colour)
    (skeleton : QMap (del G arms) (onSites sites f k))
    (fit : ∀ a ∈ arms, k (P.owner a) ∈ P.palette f a) :
    ∃ g, QMap G g ∧ ∀ v ∈ supp H, g v = f v := by
  classical
  have pick (a : ℕ) : ∃ c, a ∈ arms →
      paley (f (P.family.left a)) c ∧ paley c (f (P.family.right a)) ∧
      incident (dir G a (P.owner a)) c (k (P.owner a)) := by
    by_cases ha : a ∈ arms
    · obtain ⟨c, hc⟩ := mem_mark.1 (fit a ha)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose label good using pick
  let g (i : ℕ) := if i ∈ arms then label i else onSites sites f k i
  have old {i : ℕ} (hi : i ∉ sites ∪ arms) : g i = f i := by
    obtain ⟨hs, ha⟩ := not_or.1 (fun yes => hi (mem_union.2 yes))
    simp [g, onSites, hs, ha]
  have atSite {i : ℕ} (hi : i ∈ sites) : g i = k i := by
    simp [g, onSites, hi, disjoint_left.1 P.apart hi]
  have atArm {a : ℕ} (ha : a ∈ arms) {w : ℕ} {s : Bool} (edge : SArc G s a w) :
      incident s (g a) (g w) := by
    have ha' : a ∈ P.family.arms := by rwa [P.arm_eq]
    have ⟨left, right, site⟩ := good a ha
    rw [show g a = label a by simp [g, ha]]
    rcases ((P.star a ha).nb w).1 edge.nb with rfl | rfl | rfl
    · rw [atSite (P.owner_mem a ha), edge.eq_dir o]
      exact site
    · rw [old (P.family.left_out a ha'), edge.unique o (sarc_false.2 (P.family.incoming a ha'))]
      exact incident_false.2 left
    · rw [old (P.family.right_out a ha'), edge.unique o (sarc_true.2 (P.family.outgoing a ha'))]
      exact incident_true.2 right
  refine ⟨g, qmap_iff_sarc.2 ?_, fun v hv => old (disjoint_left.1 P.exterior hv)⟩
  intro a b s edge
  by_cases ha : a ∈ arms
  · exact atArm ha edge
  by_cases hb : b ∈ arms
  · exact incident_not.1 (atArm hb edge.symm)
  simpa [g, ha, hb] using skeleton.sarc (sarc_del.2 ⟨edge,ha,hb⟩)

end MarkedArms
end Seven.PathWord
