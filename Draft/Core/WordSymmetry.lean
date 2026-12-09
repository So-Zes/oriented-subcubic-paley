module

public import Draft.Core.OpenFront
public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# Simultaneous changes of labels and directions for path words

A tournament automorphism preserves each path sign. Negation reverses
every incidence together. A marked contact also exchanges the two ends
of its directed length-two path.
-/

namespace Seven.PathWord

open Finset

structure ColourChange where
  flip : Bool
  labels : Colour ≃ Colour
  law : ∀ (s : Bool) (a b : Colour), incident (if flip then !s else s) (labels a) (labels b) ↔ incident s a b

namespace ColourChange

def sign (C : ColourChange) (s : Bool) := if C.flip then !s else s

noncomputable def ofAut (σ : Colour → Colour) (auto : Aut σ) : ColourChange :=
  ⟨false,Equiv.ofBijective σ auto.injective.bijective_of_finite,fun _ _ _ => auto.incident_iff⟩

def negate : ColourChange where
  flip := true
  labels := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  law := by intro s a b; cases s <;> simp [incident,paley_neg]

def compose (A B : ColourChange) : ColourChange where
  flip := A.flip ^^ B.flip
  labels := A.labels.trans B.labels
  law := by
    intro s a b
    have h := (B.law (A.sign s) (A.labels a) (A.labels b)).trans (A.law s a b)
    cases ha : A.flip <;> cases hb : B.flip <;> cases s <;> simpa [sign,ha,hb] using h

theorem arc (C : ColourChange) (a b : Colour) :
    (if C.flip then paley (C.labels b) (C.labels a) else paley (C.labels a) (C.labels b)) ↔ paley a b := by
  cases flag : C.flip <;> simpa [flag,incident] using C.law true a b

def contact (C : ColourChange) : WordContact → WordContact
  | .fixed a s => .fixed a (C.sign s)
  | .marked q r s => if C.flip then .marked r q (C.sign s) else .marked q r (C.sign s)

theorem contact_labels (C : ColourChange) (p : WordContact) (f : ℕ → Colour) (x : Colour) :
    C.labels x ∈ (C.contact p).labels (C.labels ∘ f) ↔ x ∈ p.labels f := by
  cases p with
  | fixed a s => simpa [contact,WordContact.labels,sign] using C.law s (f a) x
  | marked q r s =>
    cases flag : C.flip with
    | false =>
      simp only [contact,flag,Bool.false_eq_true,ite_false,WordContact.labels,mem_mark,Function.comp_apply]
      constructor
      · rintro ⟨w,qa,ar,near⟩
        obtain ⟨u,rfl⟩ := C.labels.surjective w
        exact ⟨u,(show paley _ _ ↔ _ by simpa [flag] using C.arc (f q) u).1 qa,
          (show paley _ _ ↔ _ by simpa [flag] using C.arc u (f r)).1 ar,(C.law ..).1 near⟩
      · rintro ⟨u,qa,ar,near⟩
        exact ⟨C.labels u,by simpa [flag] using (C.arc ..).2 qa,
          by simpa [flag] using (C.arc ..).2 ar,(C.law ..).2 near⟩
    | true =>
      simp only [contact,flag,ite_true,WordContact.labels,mem_mark,Function.comp_apply]
      constructor
      · rintro ⟨w,ra,aq,near⟩
        obtain ⟨u,rfl⟩ := C.labels.surjective w
        exact ⟨u,(show paley _ _ ↔ _ by simpa [flag] using C.arc (f q) u).1 aq,
          (show paley _ _ ↔ _ by simpa [flag] using C.arc u (f r)).1 ra,(C.law ..).1 near⟩
      · rintro ⟨u,qa,ar,near⟩
        exact ⟨C.labels u,by simpa [flag] using (C.arc ..).2 ar,
          by simpa [flag] using (C.arc ..).2 qa,(C.law ..).2 near⟩

def graph (C : ColourChange) (E : ArcPin.ArcSet) := if C.flip then rev E else E

theorem qmap (C : ColourChange) (E : ArcPin.ArcSet) (f : ℕ → Colour) :
    QMap (C.graph E) (C.labels ∘ f) ↔ QMap E f := by
  cases flag : C.flip with
  | false =>
    have arc (a b) : paley (C.labels a) (C.labels b) ↔ paley a b := by simpa [flag] using C.arc a b
    simp [graph,flag,QMap,arc]
  | true =>
    have arc (a b) : paley (C.labels b) (C.labels a) ↔ paley a b := by simpa [flag] using C.arc a b
    constructor
    · intro h e he
      exact (arc _ _).1 (h (e.2,e.1) (by simpa [graph,flag] using he))
    · rintro h ⟨a,b⟩ he
      exact (arc _ _).2 (h (b,a) (by simpa [graph,flag] using he))

/-- If two starting arm anchors differ, choose their order before
sending the first label to zero and the second label to one. -/
theorem pair_normalization (x y : Colour) :
    ∃ σ : Colour → Colour, Aut σ ∧
      ((σ x=0 ∧ (σ y=0 ∨ σ y=1)) ∨ (σ y=0 ∧ σ x=1)) := by
  by_cases eq : x=y
  · obtain ⟨σ,h,zero⟩ := exists_aut_label x 0
    exact ⟨σ,h,Or.inl ⟨zero,Or.inl (eq ▸ zero)⟩⟩
  obtain one | two := paley_total eq
  · obtain ⟨σ,h,l,r⟩ := exists_aut one (by decide +kernel : paley 0 1)
    exact ⟨σ,h,Or.inl ⟨l,Or.inr r⟩⟩
  · obtain ⟨σ,h,l,r⟩ := exists_aut two (by decide +kernel : paley 0 1)
    exact ⟨σ,h,Or.inr ⟨l,r⟩⟩

end ColourChange
end Seven.PathWord
