module

public import Draft.Core.WordColours

@[expose] public section

/-!
# The no-open-arm word in Proposition 12.1

A marked site admits at least five colours and a fixed arm admits at least
three. Fixed arms are isolated. The computed front has at least six colours
after a marked site, and at least five after a fixed one. The signs on the
path arcs may be arbitrary, including the sign at a mixed first leaf.
-/

namespace Seven.PathWord

open Finset

/-- An inner path vertex, its palette, the sign toward its successor and
whether it uses a fixed arm. -/
structure Site where
  name : ℕ
  labels : Colours
  forward : Bool
  pinned : Bool
  enough : (if pinned then 3 else 5) ≤ labels.card

def names (sites : List Site) (last : ℕ) : List ℕ := sites.map Site.name ++ [last]

def first (last : ℕ) : List Site → ℕ
  | [] => last
  | x :: _ => x.name

theorem first_mem (last : ℕ) (sites : List Site) : first last sites ∈ names sites last := by
  cases sites <;> simp [first, names]

/-- A fixed arm follows only a marked site. -/
def Isolated (previous : Bool) : List Site → Prop
  | [] => True
  | x :: xs => (previous = true → x.pinned = false) ∧ Isolated x.pinned xs

/-- The path colouring respects every site's allowed colours, every edge,
and the palette of the final leaf. -/
def Fits (last : ℕ) (finish : Colours) (f : ℕ → Colour) : List Site → Prop
  | [] => f last ∈ finish
  | x :: xs => f x.name ∈ x.labels ∧
      incident x.forward (f x.name) (f (first last xs)) ∧ Fits last finish f xs

theorem fits_congr {last : ℕ} {finish : Colours} {f g : ℕ → Colour} (xs : List Site)
    (h : Fits last finish f xs) (same : ∀ i ∈ names xs last, g i = f i) :
    Fits last finish g xs := by
  induction xs with
  | nil =>
    change g last ∈ finish
    rw [same last (by simp [names])]
    exact h
  | cons x xs ih =>
    have tail (i) (hi : i ∈ names xs last) : g i = f i :=
      same i (List.mem_cons_of_mem _ hi)
    change g x.name ∈ x.labels ∧ _ ∧ _
    rw [same x.name List.mem_cons_self, tail (first last xs) (first_mem last xs)]
    exact ⟨h.1, h.2.1, ih h.2.2 tail⟩

/-- Realize the colour constraints from an arbitrary sufficiently large
incoming front. Each induction step restores the preceding vertex's name. -/
theorem from_front (xs : List Site) (last : ℕ) (finish : Colours) (ends : 3 ≤ finish.card)
    (U : Colours) (previous : Bool) (large : (if previous then 5 else 6) ≤ U.card)
    (apart : Isolated previous xs) (distinct : (names xs last).Nodup) :
    ∃ f, f (first last xs) ∈ U ∧ Fits last finish f xs := by
  induction xs generalizing U previous with
  | nil =>
    have h := inter_count U finish
    have five : 5 ≤ U.card := by
      cases previous
      · exact (by decide : 5 ≤ 6).trans large
      · exact large
    obtain ⟨a,ha⟩ := card_pos.1 (by omega : 0 < (U ∩ finish).card)
    exact ⟨fun _ => a, (mem_inter.1 ha).1, (mem_inter.1 ha).2⟩
  | cons x xs ih =>
    obtain ⟨free, nd⟩ := List.nodup_cons.1 distinct
    have meet := inter_count U x.labels
    have next : (if x.pinned then 5 else 6) ≤ (spread x.forward (U ∩ x.labels)).card := by
      have enough := x.enough
      obtain ⟨after,_⟩ := apart
      cases prev : previous <;> cases cur : x.pinned <;> simp [prev, cur] at large enough after ⊢
      all_goals first | apply spread_five | apply spread_six
      all_goals omega
    obtain ⟨f, back, rest⟩ :=
      ih (spread x.forward (U ∩ x.labels)) x.pinned next apart.2 nd
    obtain ⟨c,hc,edge⟩ := mem_spread.1 back
    let g := Function.update f x.name c
    have kept (v : ℕ) (hv : v ∈ names xs last) : g v = f v :=
      Function.update_of_ne (show v ≠ x.name from fun eq => free (eq ▸ hv)) _ _
    have atSite : g x.name = c := Function.update_self ..
    refine ⟨g, ?_, ?_, ?_, fits_congr xs rest kept⟩
    · change g x.name ∈ U
      rw [atSite]
      exact (mem_inter.1 hc).1
    · rw [atSite]
      exact (mem_inter.1 hc).2
    · rwa [atSite, kept _ (first_mem last xs)]

/-- Part (W), including a one-edge path and a third branch treated as an
isolated fixed arm. Choose arbitrary palettes of size at least three for
both leaves. -/
theorem no_open (start last : ℕ) (s : Bool) (left right : Colours) (xs : List Site)
    (left_size : 3 ≤ left.card) (right_size : 3 ≤ right.card) (apart : Isolated false xs)
    (distinct : (start :: names xs last).Nodup) :
    ∃ f, f start ∈ left ∧ incident s (f start) (f (first last xs)) ∧ Fits last right f xs := by
  obtain ⟨outside, tailNd⟩ := List.nodup_cons.1 distinct
  obtain ⟨f, step, fits⟩ := from_front xs last right right_size (spread s left) false
    (spread_six s left_size) apart tailNd
  obtain ⟨a,ha,ar⟩ := mem_spread.1 step
  let g := Function.update f start a
  have kept (v : ℕ) (hv : v ∈ names xs last) : g v = f v :=
    Function.update_of_ne (show v ≠ start from fun eq => outside (eq ▸ hv)) _ _
  have atStart : g start = a := Function.update_self ..
  refine ⟨g, ?_, ?_, fits_congr xs fits kept⟩
  · rwa [atStart]
  · rwa [atStart, kept _ (first_mem last xs)]

end Seven.PathWord
