module

public import Draft.Core.WordSegments
public import Draft.Core.DrawCovariance
public import Draft.Core.OrdinaryFront

@[expose] public section

/-! # Extending a prefix while fixing all its unused physical arms -/

namespace Seven.OneOpen

open Finset CleanWindow PathWord

theorem ordinary_origin (t : Bool) (U : Colours) (ls : List Letter) {y : PathWord.Colour} (hy : y ∈ ordinary t U ls) :
    ∃ z ∈ U, y ∈ ordinary t {z} ls := by
  induction ls generalizing t U with
  | nil => exact ⟨y,hy,mem_singleton_self _⟩
  | cons l ls ih =>
    obtain ⟨x,fromX,later⟩ := ih (!t) (spread (!t) (U∩view (palette t l))) hy
    obtain ⟨z,hz,edge⟩ := mem_spread.1 fromX
    obtain ⟨inU,inM⟩ := mem_inter.1 hz
    refine ⟨z,inU,?_⟩
    have branch : x ∈ spread (!t) ({z}∩view (palette t l)) := mem_spread.2
      ⟨z,mem_inter.2 ⟨mem_singleton_self _,inM⟩,edge⟩
    have mono (s : Bool) (A B : Colours) (cs : List Letter) (sub : A ⊆ B) : ordinary s A cs ⊆ ordinary s B cs := by
      induction cs generalizing s A B with
      | nil => exact sub
      | cons c cs rest =>
        apply rest (!s)
        intro a ha
        obtain ⟨w,hit,wa⟩ := mem_spread.1 ha
        exact mem_spread.2 ⟨w,mem_inter.2 ⟨sub (mem_inter.1 hit).1,(mem_inter.1 hit).2⟩,wa⟩
    exact mono (!t) {x} _ ls (singleton_subset_iff.2 branch) later

end Seven.OneOpen
