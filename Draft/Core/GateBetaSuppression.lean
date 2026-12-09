module

public import Draft.Core.GateBoxes

@[expose] public section

/-!
# A direct beta tip is the intermediate vertex of one reversed mark

The outside contact retains its sign, its colour and its index. A
colouring of the smaller core therefore supplies the missing centre
even when that outside contact is also the contact of another edge.
-/

namespace Seven.GateTable

def Rule.missesSite (z : ℕ) : Rule → Prop
  | .direct x y | .port _ x y _ => x≠z ∧ y≠z

theorem Rule.fit_update {r : Rule} {f : ℕ → Fin 7} {O : Outside} {z : ℕ} (v : Fin 7)
    (fresh : r.missesSite z) (fit : r.Fits f O) : r.Fits (Function.update f z v) O := by
  cases r with
  | direct x y =>
    simpa only [Rule.Fits,Function.update_of_ne fresh.1,Function.update_of_ne fresh.2] using fit
  | port k x y j =>
    simpa only [Rule.Fits,Function.update_of_ne fresh.1,Function.update_of_ne fresh.2] using fit

def tipRules (x z y j : ℕ) : List Rule := [.direct x z,.direct z y,.port .tip z z j]

/-- The private colour selected by the ordinary mark colours the restored tip. -/
theorem restore_tip {x y z j : ℕ} (xz : x≠z) (yz : y≠z) (f : ℕ → Fin 7) (O : Outside)
    (fit : (Rule.port .mark y x j).Fits f O) : ∃ v : Fin 7,
      ∀ q ∈ tipRules x z y j, q.Fits (Function.update f z v) O := by
  obtain ⟨v,left,right,atTip⟩ := fit
  refine ⟨v,?_⟩
  intro q member
  simp only [tipRules,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · simpa only [Rule.Fits,Function.update_of_ne xz,Function.update_self] using left
  · simpa only [Rule.Fits,Function.update_of_ne yz,Function.update_self] using right
  · simpa only [Rule.Fits,Kind.Fits,Function.update_self] using atTip

/-- The bad boundary words can be preserved verbatim when the signed
port at the restored tip keeps its old position in the numbering. -/
theorem Covers.expand_tip {ks : List Kind} {src dst : List Rule} {bad : List ℕ} {x z y j : ℕ}
    (cover : Covers ks src bad) (xz : x≠z) (yz : y≠z) (marked : .port .mark y x j ∈ src)
    (listed : ∀ r ∈ dst, r ∈ tipRules x z y j ∨ r ∈ src ∧ r.missesSite z) :
    Covers ks dst bad := by
  intro O zero clear
  obtain ⟨f,original⟩ := cover O zero clear
  obtain ⟨v,fits⟩ := restore_tip xz yz f O (original _ marked)
  refine ⟨Function.update f z v,?_⟩
  intro r hr
  rcases listed r hr with localRule | ⟨member,fresh⟩
  · exact fits r localRule
  · exact r.fit_update v fresh (original r member)

end Seven.GateTable
