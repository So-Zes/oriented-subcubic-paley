module

public import Draft.Parts.Basic

@[expose] public section

/-!
# A verified search for maps of small explicit graphs

A graph on the numbers `0, …, k - 1` is a list of arcs `l : List (Fin k × Fin k)`.  `comp l k` lists for every
vertex its arcs to smaller vertices; `srch T (comp l k) []` searches labels vertex by vertex (depth first), with
the tournament given by its bit table `T` (bit `7 a + b` set iff `a → b`).

* `srch_iff`: the search succeeds iff the graph has a labelling which respects all arcs.
* `lmaps_iff_srch`: the same for the tournament of the library (`paley`), with `T = paleyT`.
* `secondT`: the table of the second tournament `second`.

The kernel evaluates `srch` on literals by `decide +kernel`.
-/
namespace Seven.Obst

/-- bit table of a tournament on `Fin 7` -/
def arcB (T a b : Nat) : Bool := Nat.testBit T (7 * a + b)

/-- constraints of one vertex: (earlier vertex, `true` iff the arc goes from the earlier vertex to this one) -/
abbrev Cons := List (Nat × Bool)

/-- the label `x` of the next vertex respects its constraints, the earlier labels being `f` -/
def fits (T : Nat) (f : List Nat) (c : Cons) (x : Nat) : Bool :=
  c.all fun p => if p.2 then arcB T (f.getD p.1 0) x else arcB T x (f.getD p.1 0)

/-- depth-first search -/
def srch (T : Nat) : List Cons → List Nat → Bool
  | [], _ => true
  | c :: cs, f => (List.range 7).any fun x => fits T f c x && srch T cs (f ++ [x])

/-- the constraints of vertex `i` -/
def consOf {k : Nat} (l : List (Fin k × Fin k)) (i : Nat) : Cons :=
  l.filterMap fun e => if e.1.val = i ∧ e.2.val < i then some (e.2.val, false)
    else if e.2.val = i ∧ e.1.val < i then some (e.1.val, true) else none

/-- the constraints of all vertices -/
def comp {k : Nat} (l : List (Fin k × Fin k)) : List Cons := (List.range k).map (consOf l)

theorem srch_iff (T : Nat) : ∀ (cs : List Cons) (pre : List Nat), srch T cs pre = true ↔
    ∃ L : List Nat, L.length = cs.length ∧ (∀ x ∈ L, x < 7) ∧
      ∀ i (h : i < cs.length) (h' : i < L.length), fits T (pre ++ L.take i) cs[i] L[i] = true
  | [], pre => by simp [srch]
  | c :: cs, pre => by
    simp only [srch, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨x, hx, hf, hs⟩
      obtain ⟨L, hl, h7, hL⟩ := (srch_iff T cs (pre ++ [x])).1 hs
      refine ⟨x :: L, by simp [hl], ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hx
        · exact h7 y hy
      · intro i h h'
        cases i with
        | zero => simpa using hf
        | succ i =>
          have := hL i (by simpa using h) (by simpa using h')
          simpa [List.append_assoc] using this
    · rintro ⟨L, hl, h7, hL⟩
      cases L with
      | nil => simp at hl
      | cons x L =>
        have h0 := hL 0 (by simp) (by simp)
        rw [List.take_zero, List.append_nil] at h0
        refine ⟨x, h7 x (by simp), h0, ?_⟩
        refine (srch_iff T cs (pre ++ [x])).2 ⟨L, by simpa using hl, fun y hy => h7 y (by simp [hy]), ?_⟩
        intro i h h'
        have := hL (i + 1) (by simpa using h) (by simpa using h')
        simpa [List.append_assoc] using this

theorem mem_consOf {k : Nat} {l : List (Fin k × Fin k)} {i : Nat} {p : Nat × Bool} :
    p ∈ consOf l i ↔ ∃ e ∈ l, (e.1.val = i ∧ e.2.val < i ∧ p = (e.2.val, false)) ∨
      (¬(e.1.val = i ∧ e.2.val < i) ∧ e.2.val = i ∧ e.1.val < i ∧ p = (e.1.val, true)) := by
  simp only [consOf, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, ?_⟩
    split_ifs at h with h1 h2
    · exact Or.inl ⟨h1.1, h1.2, (Option.some.inj h).symm⟩
    · exact Or.inr ⟨h1, h2.1, h2.2, (Option.some.inj h).symm⟩
  · rintro ⟨e, he, ⟨h1, h2, rfl⟩ | ⟨h0, h1, h2, rfl⟩⟩
    · exact ⟨e, he, by simp [h1, h2]⟩
    · exact ⟨e, he, by rw [ite_eq_right h0, ite_eq_left ⟨h1, h2⟩]⟩

/-- the labellings of a list graph found by the search are exactly the respecting ones -/
theorem srch_comp_iff (T : Nat) {k : Nat} (l : List (Fin k × Fin k)) (nl : ∀ e ∈ l, e.1 ≠ e.2) :
    srch T (comp l) [] = true ↔ ∃ f : Fin k → Fin 7, ∀ e ∈ l, arcB T (f e.1) (f e.2) = true := by
  rw [srch_iff]
  have hc : (comp l).length = k := by simp [comp]
  constructor
  · rintro ⟨L, hl, h7, hL⟩
    have hlk : L.length = k := hl.trans hc
    refine ⟨fun i => ⟨L.getD i.val 0, ?_⟩, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact h7 _ (List.getElem_mem _)
    intro e he
    have get : ∀ j (hj : j < k), L.getD j 0 = L[j]'(by omega) := fun j hj => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have takeD : ∀ i j (_ : j < i) (_ : i ≤ k), (L.take i).getD j 0 = L.getD j 0 := fun i j hj _ => by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj]
    rcases lt_trichotomy e.1.val e.2.val with h | h | h
    · have hm : (e.1.val, true) ∈ consOf l e.2.val := mem_consOf.2 ⟨e, he, Or.inr ⟨by omega, rfl, h, rfl⟩⟩
      have hf := hL e.2.val (by rw [hc]; exact e.2.isLt) (by omega)
      simp only [fits, List.all_eq_true, comp, List.getElem_map, List.getElem_range, List.nil_append] at hf
      have := hf _ hm
      simp only [ite_true] at this
      rw [takeD _ _ h (by omega)] at this
      show arcB T (L.getD e.1.val 0) (L.getD e.2.val 0) = true
      rw [get _ e.2.isLt]; exact this
    · exact absurd (Fin.ext h) (nl e he)
    · have hm : (e.2.val, false) ∈ consOf l e.1.val := mem_consOf.2 ⟨e, he, Or.inl ⟨rfl, h, rfl⟩⟩
      have hf := hL e.1.val (by rw [hc]; exact e.1.isLt) (by omega)
      simp only [fits, List.all_eq_true, comp, List.getElem_map, List.getElem_range, List.nil_append] at hf
      have := hf _ hm
      simp only [Bool.false_eq_true, ite_false] at this
      rw [takeD _ _ h (by omega)] at this
      show arcB T (L.getD e.1.val 0) (L.getD e.2.val 0) = true
      rw [get _ e.1.isLt]; exact this
  · rintro ⟨f, hf⟩
    refine ⟨(List.finRange k).map fun i => (f i).val, by simp [hc], ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact (f i).isLt
    intro i h h'
    simp only [List.nil_append, fits, List.all_eq_true, comp, List.getElem_map, List.getElem_range]
    intro p hp
    have hik : i < k := by simpa [hc] using h
    have get : ∀ j (hj : j < k), ((List.finRange k).map fun i => (f i).val).getD j 0 = (f ⟨j, hj⟩).val :=
      fun j hj => by simp [List.getD_eq_getElem?_getD, hj]
    have takeD : ∀ j (hj : j < i),
        (((List.finRange k).map fun i => (f i).val).take i).getD j 0 = (f ⟨j, by omega⟩).val := fun j hj => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, ← List.getD_eq_getElem?_getD, get]
    have gi : ∀ hh, (List.finRange k)[i]'hh = ⟨i, hik⟩ := fun _ => Fin.ext (by simp)
    rw [gi]
    obtain ⟨e, he, ⟨h1, h2, rfl⟩ | ⟨_, h1, h2, rfl⟩⟩ := mem_consOf.1 hp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [takeD _ h2]
      have e1 : e.1 = ⟨i, hik⟩ := Fin.ext h1
      have := hf e he
      rw [e1] at this; exact this
    · simp only [↓reduceIte]
      rw [takeD _ h2]
      have e2 : e.2 = ⟨i, hik⟩ := Fin.ext h1
      have := hf e he
      rw [e2] at this; exact this

/-- the bit table of `paley` -/
def paleyT : Nat := 50775744452118

theorem arcB_paley : ∀ a b : Fin 7, arcB paleyT a.val b.val = true ↔ paley a b := by
  unfold arcB paleyT paley; decide +kernel

/-- a list graph has a map to the tournament -/
def LMaps {k : Nat} (l : List (Fin k × Fin k)) : Prop := ∃ f : Fin k → Fin 7, ∀ e ∈ l, paley (f e.1) (f e.2)

theorem lmaps_iff_srch {k : Nat} (l : List (Fin k × Fin k)) (nl : ∀ e ∈ l, e.1 ≠ e.2) :
    LMaps l ↔ srch paleyT (comp l) [] = true := by
  rw [srch_comp_iff _ l nl]
  simp only [LMaps, arcB_paley]

/-- the bit table of `second` -/
def secondT : Nat := 33659067845130

theorem arcB_second : ∀ a b : Fin 7, arcB secondT a.val b.val = true ↔ second a b := by
  unfold arcB secondT second; decide +kernel

theorem second_iff_srch {k : Nat} (l : List (Fin k × Fin k)) (nl : ∀ e ∈ l, e.1 ≠ e.2) :
    (∃ f : Fin k → Fin 7, ∀ e ∈ l, second (f e.1) (f e.2)) ↔ srch secondT (comp l) [] = true := by
  rw [srch_comp_iff _ l nl]
  simp only [arcB_second]

end Seven.Obst
