module

public import Draft.Core.Pentagon

@[expose] public section

/-!
# The through-vertex consequence of a pentagon

Lemma 7.3 is expressed at its first through vertex. Rerooting at the
other through vertex gives the same blocking conclusion there.
-/

namespace Seven

def ThroughAt {V : Type*} (G : Finset (V × V)) (u z w : V) : Prop :=
  ((u,z) ∈ G ∧ (z,w) ∈ G) ∨ ((w,z) ∈ G ∧ (z,u) ∈ G)

theorem ThroughAt.swap {V : Type*} {G : Finset (V × V)} {u z w : V}
    (h : ThroughAt G u z w) : ThroughAt G w z u := h.symm

def PentagonBlocks (G : Finset (ℕ × ℕ)) : Prop :=
  ∀ x a b c y, PentPath G x a b c y → Nb G x y → ThroughAt G y x a → ThroughAt G a b c →
    ∀ p, Nb G x p → p ≠ y → p ≠ a → Blocks G p x

theorem PentagonBlocks.other {G : Finset (ℕ × ℕ)} (blocks : PentagonBlocks G)
    {x a b c y p : ℕ} (pent : PentPath G x a b c y) (xy : Nb G x y)
    (tx : ThroughAt G y x a) (tb : ThroughAt G a b c)
    (bp : Nb G b p) (pc : p ≠ c) (pa : p ≠ a) : Blocks G p b := by
  obtain ⟨d,xa,ab,bc,cy⟩ := pent
  have other : PentPath G b a x y c := by
    refine ⟨?_, ab.symm,xa.symm,xy,cy.symm⟩
    simp only [List.nodup_cons,List.mem_cons,not_or] at d ⊢
    grind
  exact blocks b a x y c other bc tb.swap tx.swap p bp pc pa

end Seven
