module

public import Draft.Parts.Basic
public import Draft.Parts.Kernel.Slice

@[expose] public section

/-!
# From finite checks to maps of arc sets

The tables check orientations of a fixed graph whose vertices are numbers and whose edges are a list
`E`; the directions are bits `o 0, o 1, …`.  This file transfers such a check to an arc set `A` on any
type: if every arc of `A` is a copy of an edge of `E` under a map `g` that is injective on the vertices
of `E`, then the directions of `A` are an orientation `o`, and a labelling that respects `o` gives a map
of `A` to the tournament.
-/
namespace Seven
open Slice

/-- the arcs of the bit table are the arcs of the tournament -/
theorem arc_iff_paley : ∀ a b : Fin 7, Arc a.val b.val ↔ paley a b := by
  unfold Arc arcT paley
  decide +kernel

theorem resp_get : ∀ {E : List (ℕ × ℕ)} {o : ℕ → Bool} {f : ℕ → ℕ}, Resp E o f →
    ∀ i (h : i < E.length), Fit (o i) (f E[i].1) (f E[i].2)
  | [], _, _, _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, _, r, 0, _ => r.1
  | _ :: _, _, _, r, i + 1, h => resp_get r.2 i (Nat.lt_of_succ_lt_succ h)

section Transfer
variable {V : Type*} [DecidableEq V]

/-- the directions of the copies of the edges of `E` in `A` -/
def dirs (A : Finset (V × V)) (g : ℕ → V) (E : List (ℕ × ℕ)) (i : ℕ) : Bool :=
  decide ((g (E.getD i (0, 0)).1, g (E.getD i (0, 0)).2) ∈ A)

/-- `g` is injective on the numbers below `n` -/
def InjBelow (g : ℕ → V) (n : ℕ) : Prop := ∀ a b, a < n → b < n → g a = g b → a = b

/-- every arc of `A` is a copy of an edge of `E` -/
def Covers (A : Finset (V × V)) (g : ℕ → V) (E : List (ℕ × ℕ)) : Prop :=
  ∀ x ∈ A, ∃ e ∈ E, x = (g e.1, g e.2) ∨ x = (g e.2, g e.1)

/-- the label of a vertex: the label of its number below `n`, if there is one -/
noncomputable def pullLabel (g : ℕ → V) (n : ℕ) (f : ℕ → ℕ) (hf : ∀ v, f v < 7) (u : V) : Fin 7 := by
  classical
  exact if h : ∃ a, a < n ∧ g a = u then ⟨f h.choose, hf _⟩ else 0

theorem pullLabel_eq {g : ℕ → V} {n : ℕ} (inj : InjBelow g n) {f : ℕ → ℕ} (hf : ∀ v, f v < 7) {a : ℕ}
    (ha : a < n) : (pullLabel g n f hf (g a)).val = f a := by
  classical
  have h : ∃ b, b < n ∧ g b = g a := ⟨a, ha, rfl⟩
  have e : pullLabel g n f hf (g a) = ⟨f h.choose, hf _⟩ := by
    unfold pullLabel
    split
    · rfl
    · contradiction
  rw [e, inj _ _ h.choose_spec.1 ha h.choose_spec.2]

/-- the transfer: a labelling of the numbers that respects the directions of `A` gives a map of `A` -/
theorem maps_of_resp {A : Finset (V × V)} {E : List (ℕ × ℕ)} {n : ℕ} {g : ℕ → V} (ori : Oriented A)
    (inj : InjBelow g n) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (cov : Covers A g E) {f : ℕ → ℕ}
    (hf : ∀ v, f v < 7) (r : Resp E (dirs A g E) f) : Maps A := by
  refine ⟨pullLabel g n f hf, fun x hx => ?_⟩
  obtain ⟨e, he, c⟩ := cov x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have fit := resp_get r i hi
  have d : (E.getD i (0, 0)) = E[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have p1 := pullLabel_eq inj hf (hE _ he).1
  have p2 := pullLabel_eq inj hf (hE _ he).2
  rcases c with rfl | rfl
  · have o : dirs A g E i = true := by unfold dirs; rw [d]; exact decide_eq_true hx
    rw [o] at fit
    have := (arc_iff_paley (pullLabel g n f hf (g E[i].1)) (pullLabel g n f hf (g E[i].2))).1
    rw [p1, p2] at this
    exact this fit
  · have o : dirs A g E i = false := by
      unfold dirs; rw [d]; exact decide_eq_false (ori _ _ hx)
    rw [o] at fit
    have := (arc_iff_paley (pullLabel g n f hf (g E[i].2)) (pullLabel g n f hf (g E[i].1))).1
    rw [p1, p2] at this
    exact this fit

/-- a graph all of whose orientations have maps: every copy has a map -/
theorem maps_of_universal {A : Finset (V × V)} {E : List (ℕ × ℕ)} (U : Universal E) {n : ℕ} {g : ℕ → V}
    (ori : Oriented A) (inj : InjBelow g n) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (cov : Covers A g E) :
    Maps A := by
  obtain ⟨f, hf, r⟩ := U (dirs A g E)
  exact maps_of_resp ori inj hE cov hf r

end Transfer
end Seven
