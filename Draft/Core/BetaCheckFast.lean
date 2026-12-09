module

public import Draft.Core.BetaOpenBasis

@[expose] public section

/-!
# Certifying a single beta key

The primary square mask is reduced once for each key. The four choices
of beta path directions have separate closed numerical premises.
-/

namespace Seven.BetaChart
open SquareMasks

theorem Key.certify (e : Key) (mask : ℕ) (num : (squareMask e.o.val == mask)=true)
    (names : [e.i,e.j,e.k,e.l].Nodup)
    (read : ∀ v : Fin 7, e.lhs v = squarePair mask e.i e.j e.k 0 v ∧
      e.rhs v = squarePair mask e.i e.j e.k v 0)
    (covers : ∀ v, covered (e.lhs v)=true)
    (a : e.tipContacts false false) (b : e.tipContacts false true)
    (c : e.tipContacts true false) (d : e.tipContacts true true) : e.valid = true := by
  apply decide_eq_true
  refine ⟨names,?_,?_⟩
  · rwa [beq_iff_eq.mp num]
  · intro p q
    apply e.contacts_of_basis covers
    cases p <;> cases q
    · exact a
    · exact b
    · exact c
    · exact d

end Seven.BetaChart
