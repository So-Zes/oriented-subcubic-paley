module

public import Draft.Core.BetaOpenBasis
public import Draft.Core.BetaTipSelection

@[expose] public section

/-! Explicit tip colours for the one- and two-identification beta cases. -/

namespace Seven.BetaChart

open TipSelection

theorem Key.oneTipWitness (e : Key) (p q : Bool) (code : Nat)
    (ok : e.oneTipSelected p q code) (left first x : Bool) (a : Fin 7) :
    ∃ z w : Fin 7, incident x (sel (!first) z w) a ∧
      (if left then e.rhs (sel first z w) else e.lhs (sel first z w)) &&& row p q z w ≠ 0 :=
  ⟨zAt code (index left first x a),wAt code (index left first x a),ok left first x a⟩

theorem Key.twoTipWitness (e : Key) (p q : Bool) (code : Nat)
    (ok : e.twoTipsSelected p q code) (s : Bool) :
    ∃ w : Fin 7, (if s then e.rhs w else e.lhs w) &&& row p q 0 w ≠ 0 :=
  ⟨wAt code (dual s),ok s⟩

theorem Key.tipWitness (e : Key) (p q : Bool) (code : Nat)
    (ok : e.tipSelected p q code) : e.tipContacts p q :=
  ⟨e.oneTipWitness p q code ok.1,e.twoTipWitness p q code ok.2⟩

end Seven.BetaChart
