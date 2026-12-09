module

public import Draft.Core.BetaChecks

@[expose] public section

/-!
# Seven common four-pair certificates for the open beta boundary

Every square-side mask contains one of these seven subsets of ordered
colour pairs. Each subset meets all choices of the two outside colours
and both directions of their arcs.
-/

namespace Seven.BetaChart

/-- The cases with one or two identified subdivision vertices. -/
def Key.tipContacts (e : Key) (p q : Bool) : Prop :=
  (∀ (toLeft first x : Bool) (a : Fin 7), ∃ z w : Fin 7,
    incident x (sel (!first) z w) a ∧
      (if toLeft then e.rhs (sel first z w) else e.lhs (sel first z w)) &&& row p q z w ≠ 0) ∧
  ∀ swapped : Bool, ∃ w : Fin 7, (if swapped then e.rhs w else e.lhs w) &&& row p q 0 w ≠ 0

instance (e : Key) (p q : Bool) : Decidable (e.tipContacts p q) := by
  unfold Key.tipContacts
  infer_instance

theorem Key.contacts_of_basis (e : Key) {p q : Bool} (covers : ∀ v, covered (e.lhs v)=true)
    (tips : e.tipContacts p q) : e.contacts p q :=
  ⟨fun x y v a b => cover_live (covers v) p q x y a b,tips⟩

end Seven.BetaChart
