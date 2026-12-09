module

public import Draft.Core.GatePieces
public import Draft.Core.Requests

@[expose] public section

/-!
# Applying a gate table to a graph patch

The table quantifies only over the labels of the named boundary vertices.
The patch supplies the actual incidences. Choosing colours on each private
arm then gives one colouring on the union, also for repeated port names.
-/

namespace Seven

open Finset

structure GateShape where
  core : Finset ℕ
  pieces : Finset GatePiece

namespace GateShape

def shared (T : GateShape) (outside inside : ℕ → Fin 7) (v : ℕ) : Fin 7 :=
  if v ∈ T.core then inside v else outside v

/-- The graph-independent table assertion with directed and inequality
requests on the boundary labels. -/
def Certificate (T : GateShape) (D R : ArcPin.ArcSet) : Prop :=
  ∀ f : ℕ → Fin 7, QMap D f → (∀ e ∈ R, f e.1 ≠ f e.2) →
    ∃ c : ℕ → Fin 7, ∀ p ∈ T.pieces, p.Fits (T.shared f c)

end GateShape

/-- The private arm names appear only in the arcs of their own piece.
The remaining incidences of G have both endpoints outside X. -/
structure GatePatch (T : GateShape) (G : ArcPin.ArcSet) (X : Finset ℕ) : Prop where
  placed : ∀ p ∈ T.pieces, p.Placed
  private_parts : ∀ p ∈ T.pieces, ∀ q ∈ T.pieces, p ≠ q → Disjoint p.inner (supp q.arcs)
  core_inside : T.core ⊆ X
  arm_inside : ∀ p ∈ T.pieces, p.inner ⊆ X
  cover : G ⊆ del G X ∪ T.pieces.biUnion GatePiece.arcs

/-- Join the table's local extensions on the actual graph. All labels
outside the removed patch are preserved. -/
theorem GatePatch.restore {T : GateShape} {G D R : ArcPin.ArcSet} {X : Finset ℕ}
    (P : GatePatch T G X) (cert : T.Certificate D R) {f : ℕ → Fin 7}
    (hf : QMap (del G X ∪ D) f) (diff : ∀ e ∈ R, f e.1 ≠ f e.2) :
    ∃ g, QMap G g ∧ ∀ v, v ∉ X → g v = f v := by
  classical
  obtain ⟨base,required⟩ := qmap_union.1 hf
  obtain ⟨c,good⟩ := cert f required diff
  let fixed := T.shared f c
  have chooseMap (p : GatePiece) : ∃ g, p ∈ T.pieces →
      QMap p.arcs g ∧ ∀ v, v ∉ p.inner → g v = fixed v := by
    by_cases hp : p ∈ T.pieces
    · obtain ⟨g,hg,rest⟩ := p.realize (P.placed p hp) (good p hp)
      exact ⟨g,fun _ => ⟨hg,rest⟩⟩
    · exact ⟨fixed, fun h => (hp h).elim⟩
  choose localMap check using chooseMap
  let owner (v : ℕ) := ∃ p ∈ T.pieces, v ∈ p.inner
  let g (v : ℕ) := if h : owner v then localMap h.choose v else fixed v
  have same (p : GatePiece) (hp : p ∈ T.pieces) (v : ℕ) (hv : v ∈ supp p.arcs) :
      g v = localMap p v := by
    by_cases found : owner v
    · obtain ⟨hq,inside⟩ := found.choose_spec
      have eq : found.choose = p := by
        by_contra ne
        exact disjoint_left.1 (P.private_parts _ hq p hp ne) inside hv
      simp [g, found, eq]
    · have outside : v ∉ p.inner := fun h => found ⟨p,hp,h⟩
      simpa [g, found] using ((check p hp).2 v outside).symm
  have original (v : ℕ) (out : v ∉ X) : g v = f v := by
    have clear : ¬ owner v := by
      rintro ⟨p,hp,inside⟩
      exact out (P.arm_inside p hp inside)
    have ext : v ∉ T.core := fun h => out (P.core_inside h)
    simp [g, fixed, GateShape.shared, clear, ext]
  refine ⟨g, ?_, original⟩
  intro e he
  rcases mem_union.1 (P.cover he) with ext | piece
  · obtain ⟨_,l,r⟩ := mem_del.1 ext
    rw [original _ l, original _ r]
    exact base e ext
  · obtain ⟨p,hp,ep⟩ := mem_biUnion.1 piece
    exact ((check p hp).1.congr (same p hp)) e ep

/-- Legality conditions of the requests allowed in §14. Port identifications
must already be present in these actual names. -/
structure GateRequests (G : ArcPin.ArcSet) (X : Finset ℕ) (D R : ArcPin.ArcSet) : Prop where
  inside : X ⊆ supp G
  one : D.card ≤ 1
  budget : R.card < X.card
  separate : SeparatePorts (D ∪ R)
  distinct : ∀ e ∈ D ∪ R, e.1 ≠ e.2
  outer : ∀ e ∈ D ∪ R, ∀ v ∈ portPair e, OuterAt G X v
  opposite : ∀ e ∈ D, (e.2,e.1) ∉ G

/-- A reachable gate case contradicts the assumed failure, including the
case whose table uses no requests at all. -/
theorem CoreFailure.exclude_gate {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (inner : ObstructionTipSquare) (ends : ShortAfterErase) (girth : Girth5 G)
    {T : GateShape} {X : Finset ℕ} {D R : ArcPin.ArcSet}
    (P : GatePatch T G X) (ports : GateRequests G X D R) (cert : T.Certificate D R) : False := by
  obtain ⟨f,hf,diff⟩ := h.requests s inner ends girth ports.inside D R ports.one ports.budget
    ports.separate ports.distinct ports.outer ports.opposite
  obtain ⟨g, hg, _⟩ := P.restore cert hf diff
  exact h.bad ⟨g,hg⟩

end Seven
