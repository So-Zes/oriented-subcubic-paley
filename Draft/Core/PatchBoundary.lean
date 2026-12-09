module

public import Draft.Core.PortTemplate
public import Draft.Core.TwoRequests

@[expose] public section

/-!
# The cut of a named patch

Each listed contact gives one arc of the cut in exactly one direction.
Injectivity of the inner attachment sites is sufficient even when names
of exterior ports repeat. A six-edge patch excludes case (iv) of the
two-request lemma, since reuniting the exceptional component would leave
a cut of exactly two.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {k m : ℕ} {P : PortTemplate k m} {v : Fin k → ℕ} {p : Fin m → ℕ}

theorem PortTemplate.Chart.cut_size (q : P.Chart G v p) (ori : Oriented G) (spots : Function.Injective P.spot) :
    (cut G (range v)).card = m := by
  let x j := v (P.spot j)
  let edge j := if (x j,p j) ∈ G then (x j,p j) else (p j,x j)
  have old (j : Fin m) : x j ∈ range v := mem_range.2 ⟨_,rfl⟩
  have out (j : Fin m) := (q.outerAt j).1
  have inj : Function.Injective edge := by
    intro i j eq
    simp only [edge] at eq
    split_ifs at eq <;> simp only [Prod.mk.injEq] at eq
    · exact spots (q.patch.inj eq.1)
    · exact (out j (eq.1 ▸ old i)).elim
    · exact (out i (eq.1.symm ▸ old j)).elim
    · exact spots (q.patch.inj eq.2)
  have describe {a b : ℕ} (ain : a ∈ range v) (bout : b ∉ range v) (nb : Nb G a b) :
      ∃ j, a = x j ∧ b = p j := by
    obtain ⟨i,rfl⟩ := mem_range.1 ain
    rcases q.patch.nb i b nb with ⟨j,eq,_⟩ | ⟨j,eq,mem⟩
    · exact (bout (mem_range.2 ⟨j,eq.symm⟩)).elim
    · obtain ⟨l,_,pair⟩ := List.mem_map.1 mem
      have both := Prod.mk.inj pair
      exact ⟨l,congrArg v both.1.symm,eq.trans (congrArg p both.2.symm)⟩
  have exactCut : cut G (range v) = Finset.univ.image edge := by
    ext e
    rcases e with ⟨a,b⟩
    constructor
    · intro mem
      obtain ⟨arc,cross⟩ := mem_cut.1 mem
      by_cases ain : a ∈ range v
      · have bout : b ∉ range v := fun h => cross ⟨fun _ => h,fun _ => ain⟩
        obtain ⟨j,rfl,rfl⟩ := describe ain bout (Or.inl arc)
        exact Finset.mem_image.2 ⟨j,Finset.mem_univ _,ite_eq_left arc⟩
      · have bin : b ∈ range v := by by_contra outb; exact cross (by simp [ain,outb])
        obtain ⟨j,rfl,rfl⟩ := describe bin ain (Or.inr arc)
        exact Finset.mem_image.2 ⟨j,Finset.mem_univ _,ite_eq_right (ori _ _ arc)⟩
    · intro mem
      obtain ⟨j,_,eq⟩ := Finset.mem_image.1 mem
      rw [←eq]
      unfold edge
      split_ifs with h
      · exact mem_cut.2 ⟨h,fun same => out j (same.1 (old j))⟩
      · exact mem_cut.2 ⟨(q.contact j).resolve_left h,fun same => out j (same.2 (old j))⟩
  rw [exactCut,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

theorem C4C.three_of_cut_pos (g : C4C G) (X : Finset ℕ) (pos : 0 < (cut G X).card) :
    3 ≤ (cut G X).card := by
  let Y := X ∩ supp G
  have same : 0 < (cut G Y).card := by simpa only [Y,cut_inter_supp] using pos
  have some : Y.Nonempty := by
    by_contra! empty
    simp [empty,cut_empty] at same
  have proper : Y ⊂ supp G := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_right,?_⟩
    intro eq
    simp [eq,cut_supp] at same
  simpa only [Y,cut_inter_supp] using g.three Y proper some

theorem C4C.no_two_cut (g : C4C G) (X : Finset ℕ) : (cut G X).card ≠ 2 := by
  intro two
  have bound := g.three_of_cut_pos X (by omega)
  omega

theorem C4C.no_six_exception (g : C4C G) {X : Finset ℕ} (six : (cut G X).card = 6)
    (e f : ℕ × ℕ) : ¬ ExceptionalRequest G X e f := by
  rintro ⟨S,_,_,_,_,_,count⟩
  exact g.no_two_cut (X ∪ supp S) (by omega)

theorem C4C.no_five_exception (g : C4C G) {X : Finset ℕ} (five : (cut G X).card = 5)
    (e f : ℕ × ℕ) : ¬ ExceptionalRequest G X e f := by
  rintro ⟨S,_,_,_,_,_,count⟩
  have bound := g.three_of_cut_pos (X ∪ supp S) (by omega)
  omega

end Seven
