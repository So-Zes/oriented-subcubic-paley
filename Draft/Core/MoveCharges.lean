module

public import Draft.Core.LegMove

@[expose] public section

/-!
# Counting forbidden choices with physical arm slots

Every forbidden move charges its kept arm. Each run charges its other
arm. These two sorts of charge are disjoint, even when a run is itself
forbidden. A bound on the available arm positions thus bounds their sum.
-/

namespace Seven

open Finset

namespace LegMove

def keep (m : LegMove) (head : Bool) := if head then m.first else m.last

def other (m : LegMove) (head : Bool) := if head then m.last else m.first

def keptSite (m : LegMove) (head : Bool) := if head then m.firstSite else m.lastSite

def otherSite (m : LegMove) (head : Bool) := if head then m.lastSite else m.firstSite

theorem middle_keep (m : LegMove) (head : Bool) : (m.pin head).middle = m.keep head := by
  cases head <;> by_cases h : m.first=m.last <;> simp [pin,keep,h]

theorem kept_arm (m : LegMove) (head : Bool) : m.keep head ∈ m.arms := by
  cases head <;> simp [keep,arms]

theorem other_arm (m : LegMove) (head : Bool) : m.other head ∈ m.arms := by
  cases head <;> simp [other,arms]

theorem arms_different (m : LegMove) (head : Bool) (run : m.first≠m.last) : m.keep head≠m.other head := by
  cases head <;> simp [keep,other,run,run.symm]

end LegMove

namespace MoveFamily

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X) (keep : LegMove → Bool)

theorem keep_inj : Set.InjOn (fun m : LegMove => m.keep (keep m)) (F.moves : Set LegMove) := by
  intro m hm t ht eq
  change m.keep (keep m)=t.keep (keep t) at eq
  exact F.private_arms m hm t ht _ (m.kept_arm (keep m)) (eq.symm ▸ t.kept_arm (keep t))

theorem other_inj : Set.InjOn (fun m : LegMove => m.other (keep m)) (F.moves : Set LegMove) := by
  intro m hm t ht eq
  change m.other (keep m)=t.other (keep t) at eq
  exact F.private_arms m hm t ht _ (m.other_arm (keep m)) (eq.symm ▸ t.other_arm (keep t))

theorem pin_inj : Set.InjOn (fun m : LegMove => m.pin (keep m)) (F.moves : Set LegMove) := by
  intro m hm t ht eq
  apply F.keep_inj keep hm ht
  simpa only [LegMove.middle_keep] using congrArg ArcPin.middle eq

/-- Each two sorts of charge gives distinct members of the indicated pool. -/
theorem charge {U R : Finset LegMove} {pool : Finset ℕ} (uSub : U ⊆ F.moves) (rSub : R ⊆ F.moves)
    (allRun : ∀ m ∈ R, m.first ≠ m.last) (atKept : ∀ m ∈ U, m.keep (keep m) ∈ pool)
    (atOther : ∀ m ∈ R, m.other (keep m) ∈ pool) : U.card + R.card ≤ pool.card := by
  let u := U.image fun m => m.keep (keep m)
  let r := R.image fun m => m.other (keep m)
  have split : Disjoint u r := by
    apply disjoint_left.2
    intro a hu hr
    obtain ⟨m,hm,first⟩ := mem_image.1 hu
    obtain ⟨t,ht,last⟩ := mem_image.1 hr
    have same := F.private_arms m (uSub hm) t (rSub ht) a (first ▸ m.kept_arm _) (last ▸ t.other_arm _)
    subst t
    exact m.arms_different _ (allRun m ht) (first.trans last.symm)
  have range : u ∪ r ⊆ pool := by
    intro a ha
    rcases mem_union.1 ha with left | right
    · obtain ⟨m,hm,rfl⟩ := mem_image.1 left
      exact atKept m hm
    · obtain ⟨m,hm,rfl⟩ := mem_image.1 right
      exact atOther m hm
  have count₁ : u.card = U.card := card_image_of_injOn ((F.keep_inj keep).mono uSub)
  have count₂ : r.card = R.card := card_image_of_injOn ((F.other_inj keep).mono rSub)
  simpa only [←count₁,←count₂,←card_union_of_disjoint split] using card_le_card range

end MoveFamily
end Seven
