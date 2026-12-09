module

public import Draft.Core.GatePatch
public import Draft.Core.ClusterReduction

@[expose] public section

/-!
# From the local gate certificates to G1--G4

A failing gate supplies one cluster case. Its placed patch and legal requests
take place on actual vertex names. Only the certificate for all labellings of
its boundary comes from the finite table.
-/

namespace Seven

/-- A graph instance for a row of the gate table. -/
structure PlacedGate (G : ArcPin.ArcSet) where
  shape : GateShape
  cut : Finset ℕ
  direct : ArcPin.ArcSet
  unequal : ArcPin.ArcSet
  patch : GatePatch shape G cut
  ports : GateRequests G cut direct unequal

namespace PathReduction

variable {G : ArcPin.ArcSet} {m : ℕ} (P : PathReduction G m)

/-- The alternatives whose extension is checked in §14. -/
inductive Violation (i : Fin m) : Prop where
  | few (few : (P.onCluster i ∩ P.runs).card ≤ 1) (small : (P.effective i).card ≤ 4)
  | many (many : 2 ≤ (P.onCluster i ∩ P.runs).card) (small : (P.effective i).card ≤ 3)
  | zero (d b : ℕ) (range : P.range = .fork d b) (count : P.runCount = 0)
      (used : P.effective i ⊆ P.forbidden)
  | one (d b : ℕ) (range : P.range = .fork d b) (count : P.runCount = 1)
      (five : P.forbidden.card = 5) (all : P.effective i = P.forbidden)
  | two (d b : ℕ) (range : P.range = .fork d b) (count : P.runCount = 2)
      (four : P.forbidden.card = 4) (both : P.runs ⊆ P.onCluster i) (all : P.effective i = P.forbidden)

theorem gateBounds_iff : P.GateBounds ↔ ∀ i, ¬ P.Violation i := by
  constructor
  · intro gates i bad
    cases bad with
    | few f l => have := gates.few i f; omega
    | many f l => have := gates.many i f; omega
    | zero d b kind r cover => exact gates.zero d b kind r i cover
    | one d b kind r slots cover => exact gates.one d b kind r slots i cover
    | two d b kind r slots inCluster cover => exact gates.two d b kind r slots i inCluster cover
  · intro good
    constructor
    · intro i f
      by_contra small
      exact good i (.few f (by omega))
    · intro i f
      by_contra small
      exact good i (.many f (by omega))
    · exact fun d b range count i cover => good i (.zero d b range count cover)
    · exact fun d b range count slots i cover => good i (.one d b range count slots cover)
    · exact fun d b range count slots i both cover => good i (.two d b range count slots both cover)

/-- This is the graph-to-table link for §14. The certificate itself
quantifies only over port and cluster colours. -/
def GateCases : Prop := ∀ i, P.Violation i → ∃ Z : PlacedGate G, Z.shape.Certificate Z.direct Z.unequal

/-- A table and a valid placement for each of the enumerated cases prove
the five gate conclusions consumed by Proposition 13.6. -/
theorem gateBounds_of_cases {n : ℕ} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (inner : ObstructionTipSquare) (ends : ShortAfterErase) (girth : Girth5 G)
    (cases : P.GateCases) : P.GateBounds := by
  apply P.gateBounds_iff.2
  intro i bad
  obtain ⟨Z,cert⟩ := cases i bad
  exact h.exclude_gate s inner ends girth Z.patch Z.ports cert

end PathReduction
end Seven
