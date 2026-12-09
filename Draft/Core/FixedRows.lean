module

public import Draft.Core.OpenFront

@[expose] public section

/-! # Fixed-letter sweeps for any finite set of live arm assignments -/

namespace Seven.PathWord.FixedRows

open Finset

variable {ι : Type*}

def move (t : Bool) (x : Colour) (U : (ι → Colours)) : (ι → Colours) :=
  fun j => spread (!t) (U j ∩ row t x)

def scan (t : Bool) (U : (ι → Colours)) : List Colour → Bool × (ι → Colours)
  | [] => (t,U)
  | x::xs => scan (!t) (move t x U) xs

def Reads (L : ℕ → Colours) : Bool → List (ℕ × Bool) → List Colour → Prop
  | _,[],[] => True
  | t,(v,sg)::vs,c::cs => sg=(!t) ∧ row t c ⊆ L v ∧ Reads L (!t) vs cs
  | _,_,_ => False

theorem propagate {L : ℕ → Colours} {t : Bool} {path : List (ℕ × Bool)} {cs : List Colour}
    (reads : Reads L t path cs) (U : (ι → Colours)) (j : ι) (B : Colours) (atStart : U j ⊆ B) :
    (scan t U cs).2 j ⊆ OpenWord.front L path B := by
  induction path generalizing t cs U B with
  | nil => cases cs with | nil => exact atStart | cons => exact reads.elim
  | cons p path ih =>
    obtain ⟨v,sg⟩ := p
    cases cs with
    | nil => exact reads.elim
    | cons c cs =>
      obtain ⟨rfl,permitted,rest⟩ := reads
      apply ih rest (move t c U) (spread (!t) (B ∩ L v))
      intro w seen
      obtain ⟨y,both,edge⟩ := mem_spread.1 seen
      obtain ⟨atY,rowY⟩ := mem_inter.1 both
      exact mem_spread.2 ⟨y,mem_inter.2 ⟨atStart atY,permitted rowY⟩,edge⟩

theorem scan_origin {r : Colours} {U : (ι → Colours)} {T : Colour → (ι → Colours)}
    (start : ∀ j, ∀ x ∈ U j, ∃ z ∈ r, x ∈ T z j) (t : Bool) (cs : List Colour) :
    ∀ j, ∀ y ∈ (scan t U cs).2 j, ∃ z ∈ r, y ∈ (scan t (T z) cs).2 j := by
  induction cs generalizing t U T with
  | nil => exact start
  | cons c cs ih =>
    apply ih (T:=fun z => move t c (T z)) (U:=move t c U) _ (!t)
    intro j y hy
    obtain ⟨x,both,edge⟩ := mem_spread.1 hy
    obtain ⟨atX,keep⟩ := mem_inter.1 both
    obtain ⟨z,hz,seen⟩ := start j x atX
    exact ⟨z,hz,mem_spread.2 ⟨x,mem_inter.2 ⟨seen,keep⟩,edge⟩⟩

theorem scan_side {L : ℕ → Colours} {t : Bool} {xs : List (ℕ × Bool)} {cs : List Colour}
    (reads : Reads L t xs cs) (U : ι → Colours) (v : ℕ) :
    (scan t U cs).1=(((v,t)::xs).getLast (by simp)).2 := by
  induction xs generalizing t cs U v with
  | nil => cases cs with | nil => rfl | cons => exact reads.elim
  | cons p xs ih =>
    obtain ⟨w,sg⟩ := p
    cases cs with
    | nil => exact reads.elim
    | cons c cs =>
      obtain ⟨rfl,_,rest⟩ := reads
      exact ih rest (move t c U) w

end Seven.PathWord.FixedRows
