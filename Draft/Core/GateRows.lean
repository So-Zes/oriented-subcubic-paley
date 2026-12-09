module

public import Draft.Core.GatePorts
public import Draft.Core.GateCases

@[expose] public section

/-!
# From a numbered gate row to the original clustered reduction

The equality pattern of a row is interpreted on actual vertex names.
All requested endpoints are automatically exterior ports once identified
as exterior labels of this gate. A directed request may use a short
interior path, or specify both orientations and choose the legal one in
the original graph.
-/

namespace Seven

open Finset

namespace MoveFamily

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X) (o : Oriented G)
    (clean : NoGoodRun G K) (C : ArcPin.ArcSet)

/-- The actual labels occurring on the outside of the physical gate. -/
def gateLabels := ((F.gateShape o clean C).pieces.biUnion GatePiece.labels) \ F.gateCut o clean C

theorem labels_are_ports {v : ℕ} (hv : v ∈ F.gateLabels o clean C) : OuterAt G (F.gateCut o clean C) v := by
  obtain ⟨near,out⟩ := mem_sdiff.1 hv
  obtain ⟨p,hp,inside⟩ := mem_biUnion.1 near
  exact F.gate_boundary o clean C hp inside out

/-- Separation and counting of the requests after all outer labels of a
row have been identified. These conditions use only finite sets. -/
structure Signs (D R : ArcPin.ArcSet) : Prop where
  one : D.card ≤ 1
  room : R.card < (F.gateCut o clean C).card
  separate : SeparatePorts (D ∪ R)
  distinct : ∀ e ∈ D ∪ R, e.1 ≠ e.2
  used : ∀ e ∈ D ∪ R, portPair e ⊆ F.gateLabels o clean C

private theorem placed_row {D R : ArcPin.ArcSet} (sub : C ⊆ F.graph) (signs : F.Signs o clean C D R)
    (legal : ∀ e ∈ D, (e.2,e.1) ∉ G) (cert : (F.gateShape o clean C).Certificate D R) :
    ∃ Z : PlacedGate G, Z.shape.Certificate Z.direct Z.unequal := by
  let ports : GateRequests G (F.gateCut o clean C) D R :=
    ⟨F.gate_inside o clean C sub,signs.one,signs.room,signs.separate,signs.distinct,
      fun e he _ v => F.labels_are_ports o clean C (signs.used e he v),legal⟩
  exact ⟨⟨_,_,D,R,F.cluster_placement o clean C,ports⟩,cert⟩

/-- All choices allowed by the request tables. For a bidirectional
strategy even the accompanying inequalities may depend on the direction. -/
inductive GateRow (F : MoveFamily G K X) (o : Oriented G) (clean : NoGoodRun G K) (C : ArcPin.ArcSet) : Prop where
  | short (D R : ArcPin.ArcSet) (signs : F.Signs o clean C D R)
      (near : ∀ e ∈ D, GateShort G (F.gateCut o clean C) e.1 e.2)
      (covers : (F.gateShape o clean C).Certificate D R)
  | either (a b : ℕ) (R₁ R₂ : ArcPin.ArcSet) (forward : F.Signs o clean C {(a,b)} R₁)
      (backward : F.Signs o clean C {(b,a)} R₂)
      (first : (F.gateShape o clean C).Certificate {(a,b)} R₁)
      (last : (F.gateShape o clean C).Certificate {(b,a)} R₂)

/-- The local table needs no request for a fully extendable gate. -/
theorem GateRow.full (positive : (F.gateCut o clean C).Nonempty)
    (full : (F.gateShape o clean C).Certificate ∅ ∅) : F.GateRow o clean C := by
  refine .short ∅ ∅ ⟨by simp,by simpa using card_pos.2 positive,?_,?_,?_⟩ (by simp) full
  · simp [SeparatePorts]
  · simp
  · simp

theorem GateRow.place (girth : Girth5 G) (sub : C ⊆ F.graph) (h : F.GateRow o clean C) :
    ∃ p : PlacedGate G, p.shape.Certificate p.direct p.unequal := by
  cases h with
  | short D R signs near covers =>
    refine F.placed_row o clean C sub signs (fun e he back => ?_) covers
    have visible := signs.used e (mem_union_left _ he)
    have out (w) (hw : w ∈ portPair e) := (F.labels_are_ports o clean C (visible hw)).1
    exact (near e he).no_edge girth (out _ (mem_insert_self ..))
      (out _ (mem_insert_of_mem (mem_singleton_self _))) (Nb.of_mem' back)
  | either a b R₁ R₂ forward backward first last =>
    by_cases conflict : (b,a) ∈ G
    · apply F.placed_row o clean C sub backward _ last
      intro e he
      obtain rfl : e=(b,a) := mem_singleton.1 he
      exact o _ _ conflict
    · apply F.placed_row o clean C sub forward _ first
      intro e he
      obtain rfl : e=(a,b) := mem_singleton.1 he
      exact conflict

end MoveFamily

namespace PathReduction

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {m : ℕ} (P : PathReduction G m)

/-- The mixed physical gates now only require a table row for each
violating cluster, with its equality pattern and labelled short paths. -/
theorem gateCases_of_rows (F : MoveFamily G K X) (o : Oriented G) (clean : NoGoodRun G K)
    (girth : Girth5 G) (same : P.H = F.graph)
    (rows : ∀ i, P.Violation i → F.GateRow o clean (P.cluster i)) : P.GateCases := by
  intro i bad
  exact (rows i bad).place F o clean (P.cluster i) girth (same ▸ P.cluster_sub i)

end PathReduction
end Seven
