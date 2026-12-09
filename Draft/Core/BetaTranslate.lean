module

public import Draft.Core.BetaChecks

@[expose] public section

/-!
# Restoring the translation on the beta patch

The tables normalize one unconstrained exterior colour to zero. Adding
that colour to the beta vertices, the square corners and their boundary
gives assignments for the original exterior labels.
-/

namespace Seven.BetaChart
open SquareMasks

theorem Conditions.shift {r t : Bool} {p q u v z w : Fin 7} (h : Conditions r t p q u v z w) (a : Fin 7) :
    Conditions r t (p+a) (q+a) (u+a) (v+a) (z+a) (w+a) := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩ := h
  exact ⟨(incident_translate true p v a).2 a₁,(incident_translate true u q a).2 a₂,
    (incident_translate true u v a).2 a₃,(incident_translate (!r) p z a).2 a₄,
    (incident_translate (!r) z u a).2 a₅,(incident_translate (!t) q w a).2 a₆,
    (incident_translate (!t) w v a).2 a₇⟩

theorem Key.Solution.shift {e : Key} {r t : Bool} {L R L' R' : Fin 7 → Fin 7 → Fin 7}
    {P P' : Fin 7 → Fin 7 → Prop} (h : e.Solution r t L R P) (a : Fin 7)
    (left : ∀ z w, L' (z+a) (w+a) = L z w+a) (right : ∀ z w, R' (z+a) (w+a) = R z w+a)
    (ok : ∀ z w, P z w → P' (z+a) (w+a)) : e.Solution r t L' R' P' := by
  obtain ⟨p,q,u,v,z,w,c,inside,guards,fit⟩ := h
  refine ⟨p+a,q+a,u+a,v+a,z+a,w+a,fun j => c j+a,inside.shift a,ok z w guards,?_⟩
  rw [left,right]
  have positions : (fun j => label e.i e.j e.k p q (L z w) (R z w) j + a) =
      label e.i e.j e.k (p+a) (q+a) (L z w+a) (R z w+a) := by
    funext j
    simp only [label]
    split_ifs <;> rfl
  exact positions ▸ fit.translate a

theorem Key.open_fit (e : Key) (good : e.facts) (r t x y : Bool) (u v a b : Fin 7) :
    e.Solution r t (fun _ _ => u) (fun _ _ => v) (fun z w => incident x z a ∧ incident y w b) := by
  have sol := e.open_zero good r t x y (v-u) (a-u) (b-u)
  refine Key.Solution.shift (e:=e) (r:=r) (t:=t)
    (L':=fun _ _ => u) (R':=fun _ _ => v)
    (P':=fun z w => incident x z a ∧ incident y w b) sol u
    (fun _ _ => by simp) (fun _ _ => by simp) ?_
  intro z w old
  exact ⟨by simpa using (incident_translate x z (a-u) u).2 old.1,
    by simpa using (incident_translate y w (b-u) u).2 old.2⟩

theorem Key.half_fit (e : Key) (good : e.facts) (r t toLeft first x : Bool) (u a : Fin 7) :
    e.Solution r t (fun z w => if toLeft then sel first z w else u)
      (fun z w => if toLeft then u else sel first z w) (fun z w => incident x (sel (!first) z w) a) := by
  have sol := e.half_zero good r t toLeft first x (a-u)
  refine Key.Solution.shift (e:=e) (r:=r) (t:=t)
    (L':=fun z w => if toLeft then sel first z w else u)
    (R':=fun z w => if toLeft then u else sel first z w)
    (P':=fun z w => incident x (sel (!first) z w) a) sol u
    (fun z w => ?_) (fun z w => ?_) ?_
  · cases toLeft <;> cases first <;> simp [sel]
  · cases toLeft <;> cases first <;> simp [sel]
  · intro z w old
    cases first
    · simpa [sel] using (incident_translate x z (a-u) u).2 old
    · simpa [sel] using (incident_translate x w (a-u) u).2 old

end Seven.BetaChart
