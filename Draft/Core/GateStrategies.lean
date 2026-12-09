module

public import Draft.Core.GateNamedQueries
public import Draft.Core.GatePackedModel

@[expose] public section

/-! # Request strategies on the numbered ports of an elementary gate -/

namespace Seven.GateTable

open Finset NamedQuery

def Port.neighbour (P : Stencil) (p : Port) : Vertex ℕ :=
  match P.ports.getD p.slot (.tip 0) with
  | .tip z => .inl z
  | .moved e => .inr (e,match p with | .first _ => false | .last _ => true)

inductive RowStrategy (P : Stencil) (bad : List ℕ) (signs : ℕ) : Prop where
  | full (forbidden : bad.all (fun i => !signatureFits P.kinds signs i) = true)
  | short (a b : Port) (first : a.Proper P.kinds) (last : b.Proper P.kinds)
      (adjacent : Nb (skeleton P.edges.toFinset P.state) (a.neighbour P) (b.neighbour P))
      (forbidden : shortCheck P.kinds bad signs a b = true)

def Stencil.RowBank (P : Stencil) : Prop :=
  ∃ words bad : List ℕ,
    coverage (radices P.kinds) P.rules words ||| exceptions bad = Slice.ones (radices P.kinds) ∧
    ∀ signs : Fin (2^P.ports.length), RowStrategy P bad signs

inductive WithinTwo {V : Type*} (A : Finset (V × V)) (u v : V) : Prop where
  | edge (near : Nb A u v)
  | two (different : u≠v) (z : V) (first : Nb A u z) (last : Nb A z v)

structure QueryRow (P : Stencil) (bad : List ℕ) (signs : ℕ) (cls : Slot P.kinds → Slot P.kinds)
    (q : Query (Slot P.kinds)) : Prop where
  legal : q.Legal 4
  used : UsesReps cls q
  clear : clears P.kinds bad signs cls q=true

/-- Any occurrences of the two names may certify the short physical arc. -/
def NamedNear (P : Stencil) (cls : Slot P.kinds → Slot P.kinds) (q : Query (Slot P.kinds)) : Prop :=
  ∀ e ∈ q.direct, ∃ a b : Slot P.kinds, cls a=e.1 ∧ cls b=e.2 ∧
    Nb (skeleton P.edges.toFinset P.state) (a.port.neighbour P) (b.port.neighbour P)

inductive NamedStrategy (P : Stencil) (bad : List ℕ) (signs : ℕ) (cls : Slot P.kinds → Slot P.kinds) : Prop where
  | simple (row : RowStrategy P bad signs)
  | short (q : Query (Slot P.kinds)) (row : QueryRow P bad signs cls q)
      (near : NamedNear P cls q)
  | either (a b : Slot P.kinds) (f g : List (Slot P.kinds × Slot P.kinds))
      (forward : QueryRow P bad signs cls ⟨some (a,b),f⟩)
      (backward : QueryRow P bad signs cls ⟨some (b,a),g⟩)

/-- The numerical domain is independent of the original graph and contains
only the ordered ports of this particular stencil. -/
def Stencil.NamedBank (P : Stencil) : Prop :=
  ∃ (bad : List ℕ) (bans : Finset (Slot P.kinds × Slot P.kinds)), Covers P.kinds P.rules bad ∧
    (∀ e ∈ bans, WithinTwo (skeleton P.edges.toFinset P.state) (e.1.port.neighbour P) (e.2.port.neighbour P)) ∧
    ∀ (signs : Fin (2^P.ports.length)) (cls : Slot P.kinds → Slot P.kinds),
      (∀ i, cls i ≤ i) → (∀ i, cls (cls i)=cls i) → (∀ e ∈ bans, cls e.1≠cls e.2) →
      (∃ w ∈ bad, signatureFits P.kinds signs w=true ∧ Compatible cls w) → NamedStrategy P bad signs cls

theorem Stencil.NamedBank.empty {P : Stencil} (cover : Covers P.kinds P.rules []) : P.NamedBank := by
  exact ⟨[],∅,cover,by simp,by simp⟩

theorem Stencil.NamedBank.simple {P : Stencil} {bad : List ℕ} (cover : Covers P.kinds P.rules bad)
    (rows : ∀ signs : Fin (2^P.ports.length), RowStrategy P bad signs) : P.NamedBank := by
  exact ⟨bad,∅,cover,by simp,fun signs _ _ _ _ _ => .simple (rows signs)⟩

theorem Stencil.NamedBank.of_short {P : Stencil} (old : P.RowBank) : P.NamedBank := by
  obtain ⟨ws,bad,table,rows⟩ := old
  exact .simple (cover_of_table P.tagged table) rows

end Seven.GateTable
