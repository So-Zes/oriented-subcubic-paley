module

public import Draft.Core.GateStrategies

@[expose] public section

/-!
# A single inequality between neighbouring gate ports

The two inner neighbours at distance at most two force different exterior
names. Selecting their canonical representatives therefore gives a legal
one-edge matching, including when other ports share either name.
-/

namespace Seven.GateTable

open Finset NamedQuery

def equalityCheck {ks : List Kind} (bad : List ℕ) (signs : ℕ) (a b : Slot ks) : Bool :=
  bad.all fun w => !signatureFits ks signs w || (reading a w == reading b w)

inductive SingleRequest (P : Stencil) (bad : List ℕ) (signs : ℕ) : Prop where
  | basic (row : RowStrategy P bad signs)
  | different (a b : Slot P.kinds) (close : WithinTwo (skeleton P.edges.toFinset P.state)
      (a.port.neighbour P) (b.port.neighbour P)) (checked : equalityCheck bad signs a b=true)

theorem single_inequality {P : Stencil} {bad : List ℕ} {signs : ℕ} {cls : Slot P.kinds → Slot P.kinds}
    (fixed : ∀ i, cls (cls i)=cls i) (a b : Slot P.kinds) (ne : cls a≠cls b)
    (checked : equalityCheck bad signs a b=true) : NamedStrategy P bad signs cls := by
  let q : Query (Slot P.kinds) := ⟨none,[(cls a,cls b)]⟩
  have noArc : q.direct=∅ := rfl
  have edge : q.ineq={(cls a,cls b)} := by simp [q,Query.ineq]
  apply NamedStrategy.short q _ (by simp [NamedNear,noArc])
  refine ⟨?_,?_,?_⟩
  · simp [Query.Legal,noArc,edge,Matched,ne]
  · intro e he
    obtain rfl : e=(cls a,cls b) := by simpa [noArc,edge] using he
    exact ⟨fixed a,fixed b⟩
  · apply List.all_eq_true.2
    intro w hw
    by_cases sig : signatureFits P.kinds signs w=true
    · by_cases comp : Compatible cls w
      · have colours : reading a w=reading b w := by
          simpa only [sig,Bool.not_true,Bool.false_or,beq_iff_eq] using List.all_eq_true.1 checked w hw
        have refuse : ¬AtQuery q w := by
          intro got
          have requested := got.2 (cls a,cls b) (edge.symm ▸ mem_singleton_self _)
          exact requested ((comp a).symm.trans (colours.trans (comp b)))
        simp [sig,comp,refuse]
      · simp [comp]
    · simp [sig]

/-- Supplying short directed requests and short-distance inequalities for
all actually exceptional signatures suffices for the physical bank. -/
theorem Stencil.NamedBank.single {P : Stencil} {bad : List ℕ} (cover : Covers P.kinds P.rules bad)
    (rows : ∀ signs : Fin (2^P.ports.length), (∃ w ∈ bad, signatureFits P.kinds signs w=true) →
      SingleRequest P bad signs) : P.NamedBank := by
  classical
  let bans : Finset (Slot P.kinds × Slot P.kinds) := univ.filter fun e =>
    WithinTwo (skeleton P.edges.toFinset P.state) (e.1.port.neighbour P) (e.2.port.neighbour P)
  refine ⟨bad,bans,cover,fun e he => (mem_filter.1 he).2,?_⟩
  intro signs cls _ fixed apart live
  obtain ⟨w,hw,sig,_⟩ := live
  cases rows signs ⟨w,hw,sig⟩ with
  | basic raw => exact .simple raw
  | different a b close check =>
    exact single_inequality fixed a b (apart (a,b) (mem_filter.2 ⟨mem_univ _,close⟩)) check

end Seven.GateTable
