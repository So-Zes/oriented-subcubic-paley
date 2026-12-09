module

public import Draft.Core.BetaTranslate

@[expose] public section

/-!
# Colouring a beta patch with identified boundary sites

Each of the two spare square ports either carries an old colour or is
one of the subdivision sites of the beta patch. The two ports are
different. An exposed subdivision site respects its prescribed arc.
-/

namespace Seven.BetaChart

def portColour (slot : Option Bool) (old z w : Fin 7) : Fin 7 :=
  slot.elim old (fun i => sel i z w)

def Free (l r : Option Bool) (dir : Bool → Bool) (outer : Bool → Fin 7) (z w : Fin 7) : Prop :=
  ∀ b, l ≠ some b → r ≠ some b → incident (dir b) (sel b z w) (outer b)

theorem Key.Solution.weaken {e : Key} {r t : Bool} {L R : Fin 7 → Fin 7 → Fin 7}
    {P P' : Fin 7 → Fin 7 → Prop} (h : e.Solution r t L R P)
    (imp : ∀ z w, P z w → P' z w) : e.Solution r t L R P' := by
  obtain ⟨p,q,u,v,z,w,c,core,prop,fit⟩ := h
  exact ⟨p,q,u,v,z,w,c,core,imp z w prop,fit⟩

theorem Key.place (e : Key) (good : e.facts) (s t : Bool) (l r : Option Bool)
    (apart : ∀ b, l=some b → r≠some b)
    (oldL oldR : Fin 7) (dir : Bool → Bool) (outer : Bool → Fin 7) :
    e.Solution s t (portColour l oldL) (portColour r oldR) (Free l r dir outer) := by
  cases l with
  | none =>
    cases r with
    | none =>
      apply (e.open_fit good s t (dir true) (dir false) oldL oldR (outer true) (outer false)).weaken
      intro z w h b _ _
      cases b
      · exact h.2
      · exact h.1
    | some b =>
      apply (e.half_fit good s t false b (dir (!b)) oldL (outer (!b))).weaken
      intro z w h j _ h'
      cases b <;> cases j <;> simp_all [sel]
  | some a =>
    cases r with
    | none =>
      apply (e.half_fit good s t true a (dir (!a)) oldR (outer (!a))).weaken
      intro z w h j h' _
      cases a <;> cases j <;> simp_all [sel]
    | some b =>
      have ne : a ≠ b := fun eq => apart a rfl (eq ▸ rfl)
      cases a <;> cases b <;> try contradiction
      · apply (e.closed good s t true).weaken
        intro z w _ j h₁ h₂
        cases j <;> contradiction
      · apply (e.closed good s t false).weaken
        intro z w _ j h₁ h₂
        cases j <;> contradiction

end Seven.BetaChart
