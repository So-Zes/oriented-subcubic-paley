module

public import Draft.Core.WordSymmetry

@[expose] public section

/-!
# Transporting the actual terminal front through normalization

The physical exterior map can be translated, scaled and globally reversed
before reading a finite state. A solution for that single normalized map
produces a solution for its original boundary data.
-/

namespace Seven.PathWord

open Finset

namespace ColourChange

def word (C : ColourChange) (W : OpenWord) : OpenWord where
  path := W.path.map fun p => (p.1,C.sign p.2)
  last := W.last
  openArms := W.openArms
  links := C.graph W.links
  required := C.graph W.required
  contacts := W.contacts.image fun p => (p.1,C.contact p.2)

theorem palette (C : ColourChange) (W : OpenWord) (f : ℕ → Colour) (v : ℕ) (x : Colour) :
    C.labels x ∈ (C.word W).palette (C.labels ∘ f) v ↔ x ∈ W.palette f v := by
  simp only [OpenWord.palette,mem_filter,mem_univ,true_and]
  constructor
  · intro test p hp atV
    exact (C.contact_labels _ _ _).1 (test _ (mem_image_of_mem _ hp) atV)
  · intro test p hp atV
    obtain ⟨q,hq,rfl⟩ := mem_image.1 hp
    exact (C.contact_labels _ _ _).2 (test _ hq atV)

private theorem spread_iff (C : ColourChange) {U V : Colours} (s : Bool)
    (correspond : ∀ a, C.labels a ∈ V ↔ a ∈ U) (x : Colour) :
    C.labels x ∈ spread (C.sign s) V ↔ x ∈ spread s U := by
  constructor
  · intro h
    obtain ⟨w,on,ar⟩ := mem_spread.1 h
    obtain ⟨a,rfl⟩ := C.labels.surjective w
    exact mem_spread.2 ⟨a,(correspond a).1 on,(C.law s ..).1 ar⟩
  · intro h
    obtain ⟨a,on,ar⟩ := mem_spread.1 h
    exact mem_spread.2 ⟨C.labels a,(correspond a).2 on,(C.law s ..).2 ar⟩

theorem fronts (C : ColourChange) {L M : ℕ → Colours}
    (correspond : ∀ v a, C.labels a ∈ M v ↔ a ∈ L v) (xs : List (ℕ × Bool))
    (U V : Colours) (start : ∀ a, C.labels a ∈ V ↔ a ∈ U) (x : Colour) :
    C.labels x ∈ OpenWord.front M (xs.map fun p => (p.1,C.sign p.2)) V ↔ x ∈ OpenWord.front L xs U := by
  induction xs generalizing V U with
  | nil => exact start x
  | cons p xs ih =>
    obtain ⟨v,s⟩ := p
    change C.labels x ∈ OpenWord.front M _ (spread (C.sign s) (V ∩ M v)) ↔ x ∈ OpenWord.front L xs (spread s (U ∩ L v))
    apply ih
    apply C.spread_iff
    intro a
    simp only [mem_inter,start,correspond]

theorem terminal (C : ColourChange) (W : OpenWord) (a : ℕ → Colour) :
    (OpenWord.front ((C.word W).palette (C.labels ∘ a)) (C.word W).path univ ∩
      (C.word W).palette (C.labels ∘ a) (C.word W).last).Nonempty ↔
    (OpenWord.front (W.palette a) W.path univ ∩ W.palette a W.last).Nonempty := by
  have same (x) := C.fronts (C.palette W a) W.path univ univ (by simp) x
  constructor
  · rintro ⟨y,hit⟩
    obtain ⟨x,rfl⟩ := C.labels.surjective y
    obtain ⟨on,done⟩ := mem_inter.1 hit
    exact ⟨x,mem_inter.2 ⟨(same x).1 on,(C.palette W a W.last x).1 done⟩⟩
  · rintro ⟨x,hit⟩
    obtain ⟨on,done⟩ := mem_inter.1 hit
    exact ⟨C.labels x,mem_inter.2 ⟨(same x).2 on,(C.palette W a W.last x).2 done⟩⟩

end ColourChange

namespace OpenWord

def Success (W : OpenWord) (f : ℕ → Colour) := ∃ a : ℕ → Colour,
  (∀ i, i ∉ W.openArms → a i = f i) ∧ QMap W.links a ∧
    (front (W.palette a) W.path univ ∩ W.palette a W.last).Nonempty

theorem normalize (W : OpenWord) (C : ColourChange) (f : ℕ → Colour) :
    (C.word W).Success (C.labels ∘ f) ↔ W.Success f := by
  constructor
  · rintro ⟨b,same,links,finish⟩
    let a := C.labels.symm ∘ b
    have eq : C.labels ∘ a=b := by funext v; simp [a]
    rw [← eq] at links finish
    exact ⟨a,fun v hv => C.labels.injective ((congrFun eq v).trans (same v hv)),
      (C.qmap W.links a).1 links,(C.terminal W a).1 finish⟩
  · rintro ⟨a,same,links,finish⟩
    exact ⟨C.labels ∘ a,fun v hv => congrArg C.labels (same v hv),
      (C.qmap W.links a).2 links,(C.terminal W a).2 finish⟩

/-- The change of coordinates may depend on the exterior labels of this
specific instance, as needed at both anchors of a pair of runs. -/
theorem certificate_of_normalized (W : OpenWord)
    (result : ∀ f : ℕ → Colour, QMap W.required f → ∃ C : ColourChange,
      (C.word W).Success (C.labels ∘ f)) : W.FrontCertificate := by
  intro f req
  obtain ⟨C,done⟩ := result f req
  exact (W.normalize C f).1 done

end OpenWord
end Seven.PathWord
