module

public import Draft.Core.Pentagon
public import Draft.Parts.Arcs.Vertex

@[expose] public section

/-!
# Short paths forbid chords of a named patch

An injective copy of a graph of diameter at most three in a graph of
girth at least five is induced. Two outside ports at distance one or
two in the patch cannot coincide. These arguments apply before any
orientations for the patch table are read.
-/

namespace Seven

variable {V : Type*} [DecidableEq V]

def ShortAlternative (E : Finset (V × V)) (i j : V) : Prop :=
  (∃ a, Nb E i a ∧ Nb E a j) ∨ ∃ a b, i ≠ b ∧ a ≠ j ∧ Nb E i a ∧ Nb E a b ∧ Nb E b j

instance {V : Type*} [DecidableEq V] [Fintype V] (E : Finset (V × V)) (i j : V) :
    Decidable (ShortAlternative E i j) := by unfold ShortAlternative; infer_instance

/-- Every signed edge of the source supplies just an undirected adjacency. -/
def TemplateCopy {W : Type*} (E : Finset (V × V)) (G : Finset (W × W)) (v : V → W) : Prop :=
  Function.Injective v ∧ ∀ e ∈ E, Nb G (v e.1) (v e.2)

omit [DecidableEq V] in
theorem TemplateCopy.nb {W : Type*} {E : Finset (V × V)} {G : Finset (W × W)} {v : V → W}
    (copy : TemplateCopy E G v) {i j : V} (e : Nb E i j) : Nb G (v i) (v j) := by
  rcases e with e | e
  · exact copy.2 _ e
  · exact (copy.2 _ e).symm

omit [DecidableEq V] in
theorem TemplateCopy.induced {W : Type*} {E : Finset (V × V)} {G : Finset (W × W)} {v : V → W}
    (copy : TemplateCopy E G v) (girth : Girth5 G)
    (short : ∀ i j, i = j ∨ Nb E i j ∨ ShortAlternative E i j) {i j : V} :
    Nb G (v i) (v j) ↔ Nb E i j := by
  refine ⟨fun nb => ?_,copy.nb⟩
  rcases short i j with rfl | edge | ⟨a,ia,aj⟩ | ⟨a,b,ib,aj,ia,ab,bj⟩
  · exact False.elim (girth.nb_ne nb rfl)
  · exact edge
  · exact False.elim (girth.three _ _ _ (copy.nb ia) (copy.nb aj) nb)
  · exact False.elim (girth.four _ _ _ _ (copy.1.ne ib) (copy.1.ne aj) (copy.nb ia) (copy.nb ab) (copy.nb bj) nb.symm)

omit [DecidableEq V] in
theorem TemplateCopy.port_ne {W : Type*} {E : Finset (V × V)} {G : Finset (W × W)} {v : V → W}
    (copy : TemplateCopy E G v) (girth : Girth5 G) {i j : V} (ij : i ≠ j) {p q : W}
    (ip : Nb G (v i) p) (jq : Nb G (v j) q) (out : ∀ a, p ≠ v a)
    (short : Nb E i j ∨ ∃ a, Nb E i a ∧ Nb E a j) : p ≠ q := by
  rintro rfl
  rcases short with e | ⟨a,ia,aj⟩
  · exact girth.three _ _ _ (copy.nb e) jq ip
  · exact girth.four (v i) (v a) (v j) p (copy.1.ne ij) (out a).symm (copy.nb ia) (copy.nb aj) jq ip.symm

end Seven
