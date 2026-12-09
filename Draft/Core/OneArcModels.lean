module

public import Draft.Core.ShapeNames
public import Draft.Core.FourPoleDensity

@[expose] public section

/-!
# Finite templates at one requested arc

Test the full template and the subgraphs obtained by deleting either
possible subdivision vertex. A passing template is a square with both
opposite pairs closed by two-edge paths. Its marked arc lies on the square.
-/

namespace Seven.PairTable

private def before (A : Finset Edge) (e : Edge) : Bool :=
  decide ((supp A).card < 2 ∨ 2 * (A.erase e).card + 4 ≤ 3 * (supp A).card)

private def passes (l : List Edge) (e : Edge) : Bool :=
  let A := l.toFinset
  before A e && before (del A {4}) e && before (del A {5}) e

private def fails (l : List Edge) : Bool := l.all fun e => !(passes l e)

def rim (s : Bool) : List Edge :=
  if s then [(2,0),(3,0),(2,1),(3,1)] else [(0,2),(0,3),(1,2),(1,3)]

private theorem diamond_fails : ∀ r l, fails (diamond r l) = true := by decide +kernel

private theorem four_test : ∀ s r l t k,
    (four s r l t k).all (fun e =>
      !(passes (four s r l t k) e) || (l && k && (packed (rim s)).testBit (index e))) = true := by
  decide +kernel

private theorem sporadic_fails :
    sporadic.all (fun l => fails l && fails (l.map Prod.swap)) = true := by decide +kernel

private theorem accepted {l : List Edge} {e : Edge} (shape : Shape l) (he : e ∈ l)
    (p : passes l e = true) : ∃ s r t, l = four s r true t true ∧ e ∈ rim s := by
  have no {k : List Edge} (none : fails k = true) (present : e ∈ k) :
      passes k e = true → False := by
    have := List.all_eq_true.1 none e present
    simpa using this
  cases shape with
  | gamma r k => exact (no (diamond_fails r k) he p).elim
  | square s r k t j =>
    have check := List.all_eq_true.1 (four_test s r k t j) e he
    simp only [p, Bool.not_true, Bool.false_or, Bool.and_eq_true, bit_iff] at check
    obtain ⟨⟨rfl, rfl⟩, member⟩ := check
    exact ⟨s, r, t, rfl, member⟩
  | spor k hk => exact (no (Bool.and_eq_true_iff.1 (List.all_eq_true.1 sporadic_fails _ hk)).1 he p).elim
  | reversed k hk => exact (no (Bool.and_eq_true_iff.1 (List.all_eq_true.1 sporadic_fails _ hk)).2 he p).elim

private theorem distances : ∀ s r t,
    (supp (four s r true t true).toFinset).card = 6 ∧
      (four s r true t true).toFinset.card = 8 := by decide +kernel

/-- The actual equality-case witness for Section 5.1(b). The names are
injective on the six vertices, the requested arc belongs to the square,
and the old arcs on the six sites are specified in their entirety. -/
def BetaRim (G : Finset (ℕ × ℕ)) (X : Finset ℕ) (e : ℕ × ℕ) : Prop :=
  ∃ (s r t : Bool) (g : Fin 8 → ℕ),
    let A := (four s r true t true).toFinset
    let S := ren g A
    Set.InjOn g (supp A) ∧ e ∈ arcsOf g (rim s) ∧ supp S ⊆ supp G \ X ∧
      (supp S).card = 6 ∧ (cut G (supp S)).card = 4 ∧ inside G (supp S) = S.erase e

/-- If a small model contains the requested arc, its unique possible form
is recorded on the original vertex names. -/
theorem copied_beta_rim {G S : Finset (ℕ × ℕ)} {X : Finset ℕ} {e : ℕ × ℕ} {l : List Edge}
    (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (old : supp S ⊆ supp G \ X) (shape : Shape l) (copied : Copy l S)
    (inPatch : S ⊆ insert e (del G X)) (present : e ∈ S) : BetaRim G X e := by
  obtain ⟨g, hg, rfl⟩ := copied
  simp only [arcsOf_eq_ren] at old inPatch present
  obtain ⟨m, hm, rfl⟩ := mem_ren.1 present
  have test (D : Finset Edge) (small : D ⊆ l.toFinset) : before D m = true := by
    apply decide_eq_true
    by_cases pair : 2 ≤ (supp D).card
    · exact Or.inr (h.copied_shore_density sub large hg small hm inPatch old pair)
    · exact Or.inl (by omega)
  have pass : passes l m = true := by
    simp only [passes, Bool.and_eq_true]
    exact ⟨⟨test _ Finset.Subset.rfl, test _ del_subset⟩, test _ del_subset⟩
  obtain ⟨s, r, t, rfl, onRim⟩ := accepted shape (List.mem_toFinset.1 hm) pass
  have counts := distances s r t
  have vertices := (card_supp_ren hg).trans counts.1
  have edges := (card_ren hg).trans counts.2
  have insideOld := (Finset.subset_insert_iff.1 inPatch).trans del_subset
  have tight := h.one_arc_tight sub large old (by omega) insideOld (by omega)
  exact ⟨s, r, t, g, hg, arcsOf_eq_ren g _ ▸ map_mem_ren (List.mem_toFinset.2 onRim),
    old, vertices, tight.2⟩

end Seven.PairTable
