module

public import Draft.Parts.Arcs.Vertex
public import Draft.Lemmas.L20i_ThreePath

@[expose] public section

/-!
# Labels

Decidability of `paley` and `incident`, common neighbours of labels, the automorphisms of the label tournament
and their transitivity, reversal.
-/
namespace Seven

instance decidablePaley (a b : Fin 7) : Decidable (paley a b) := by unfold paley; infer_instance
instance decidableIncident (s : Bool) (a b : Fin 7) : Decidable (incident s a b) := by unfold incident; infer_instance

section Labels
variable {a b c d : Fin 7} {s t : Bool}

@[simp] theorem incident_true : incident true a b ↔ paley a b := by simp [incident]
@[simp] theorem incident_false : incident false a b ↔ paley b a := by simp [incident]
theorem incident_not : incident (!s) a b ↔ incident s b a := by cases s <;> simp

theorem paley_irrefl (a : Fin 7) : ¬ paley a a := by revert a; decide +kernel
theorem paley_asymm (h : paley a b) : ¬ paley b a := paley_extension.1.1 a b h
theorem paley_ne (h : paley a b) : a ≠ b := by rintro rfl; exact paley_irrefl _ h
theorem paley_total (h : a ≠ b) : paley a b ∨ paley b a := paley_extension.1.2 a b h
theorem incident_ne (h : incident s a b) : a ≠ b := by
  cases s
  · exact (paley_ne (incident_false.1 h)).symm
  · exact paley_ne (incident_true.1 h)
theorem exists_incident (h : a ≠ b) : ∃ s, incident s a b :=
  (paley_total h).elim (fun h => ⟨true, incident_true.2 h⟩) fun h => ⟨false, incident_false.2 h⟩

/-- any label has a neighbour in both senses -/
theorem exists_next (s : Bool) (a : Fin 7) : ∃ c, incident s a c := by revert s a; decide +kernel
/-- two labels have a common neighbour in the same sense, also if they are equal -/
theorem exists_common (s : Bool) (a b : Fin 7) : ∃ c, incident s a c ∧ incident s b c := by
  revert s a b; decide +kernel
/-- the same, seen from the new vertex -/
theorem exists_common' (s : Bool) (a b : Fin 7) : ∃ c, incident s c a ∧ incident s c b := by
  obtain ⟨c, h, k⟩ := exists_common (!s) a b
  exact ⟨c, incident_not.1 h, incident_not.1 k⟩
/-- two different labels have a common neighbour in any senses -/
theorem exists_between (h : a ≠ b) (s t : Bool) : ∃ c, incident s a c ∧ incident t b c :=
  paley_extension.2 a b h s t
theorem exists_between' (h : a ≠ b) (s t : Bool) : ∃ c, incident s c a ∧ incident t c b := by
  obtain ⟨c, h, k⟩ := exists_between h (!s) (!t)
  exact ⟨c, incident_not.1 h, incident_not.1 k⟩
/-- a directed path of length two joins two labels iff they are different -/
theorem exists_mid_iff : (∃ z, paley a z ∧ paley z b) ↔ a ≠ b := by revert a b; decide +kernel

/-! ### automorphisms -/

/-- preserves the label tournament -/
def Aut (σ : Fin 7 → Fin 7) : Prop := ∀ a b, paley a b → paley (σ a) (σ b)

variable {σ τ : Fin 7 → Fin 7}

theorem Aut.paley (h : Aut σ) (k : paley a b) : Seven.paley (σ a) (σ b) := h a b k
theorem Aut.incident (h : Aut σ) (k : incident s a b) : Seven.incident s (σ a) (σ b) := by
  cases s
  · exact incident_false.2 (h _ _ (incident_false.1 k))
  · exact incident_true.2 (h _ _ (incident_true.1 k))
theorem Aut.injective (h : Aut σ) : Function.Injective σ := fun a b e => by
  by_contra n
  rcases paley_total n with k | k <;> exact paley_ne (h _ _ k) (by simp [e])
theorem Aut.paley_iff (h : Aut σ) : Seven.paley (σ a) (σ b) ↔ Seven.paley a b := by
  refine ⟨fun k => ?_, h a b⟩
  rcases paley_total (fun e : a = b => paley_ne k (by rw [e])) with l | l
  · exact l
  · exact absurd k (paley_asymm (h _ _ l))
theorem Aut.incident_iff (h : Aut σ) : Seven.incident s (σ a) (σ b) ↔ Seven.incident s a b := by
  cases s <;> simp [h.paley_iff]
theorem Aut.comp (h : Aut σ) (k : Aut τ) : Aut (σ ∘ τ) := fun a b l => h _ _ (k a b l)
theorem aut_id : Aut id := fun _ _ h => h

/-- the 21 automorphisms: a multiplier 1, 2 or 4 and a translation -/
theorem aut_affine (m : Fin 7) (hm : m = 1 ∨ m = 2 ∨ m = 4) (t : Fin 7) : Aut fun x => m * x + t := by
  unfold Aut
  rcases hm with rfl | rfl | rfl <;> revert t <;> decide +kernel

/-- transitive on arcs -/
theorem exists_aut (h : paley a b) (k : paley c d) : ∃ σ, Aut σ ∧ σ a = c ∧ σ b = d := by
  have key : ∀ a b : Fin 7, paley a b → ∃ m : Fin 7, (m = 1 ∨ m = 2 ∨ m = 4) ∧ m * (b - a) = 1 := by
    decide +kernel
  have back : ∀ c d : Fin 7, paley c d → d - c = 1 ∨ d - c = 2 ∨ d - c = 4 := by decide +kernel
  obtain ⟨m, hm, e⟩ := key a b h
  have A₁ := aut_affine m hm (-(m * a))
  have A₂ := aut_affine (d - c) (back c d k) c
  have x : ∀ m a b : Fin 7, m * (b - a) = 1 → m * a + -(m * a) = 0 ∧ m * b + -(m * a) = 1 := by decide +kernel
  have y : ∀ c d : Fin 7, (d - c) * 0 + c = c ∧ (d - c) * 1 + c = d := by decide +kernel
  refine ⟨_, A₂.comp A₁, ?_, ?_⟩
  · simp only [Function.comp, (x m a b e).1, (y c d).1]
  · simp only [Function.comp, (x m a b e).2, (y c d).2]
theorem exists_aut_incident (h : incident s a b) (k : incident s c d) : ∃ σ, Aut σ ∧ σ a = c ∧ σ b = d := by
  cases s
  · obtain ⟨σ, x, y, z⟩ := exists_aut (incident_false.1 h) (incident_false.1 k); exact ⟨σ, x, z, y⟩
  · exact exists_aut (incident_true.1 h) (incident_true.1 k)
/-- transitive on labels -/
theorem exists_aut_label (a c : Fin 7) : ∃ σ, Aut σ ∧ σ a = c := by
  obtain ⟨b, h⟩ := exists_next true a
  obtain ⟨d, k⟩ := exists_next true c
  obtain ⟨σ, x, y, _⟩ := exists_aut_incident h k
  exact ⟨σ, x, y⟩

/-- Two labels a, b with neighbours in the senses s, t: any pair c, d can be moved there, except when a = b,
the senses are different and c = d. -/
theorem exists_aut_pair (a b c d : Fin 7) (s t : Bool) (h : a ≠ b ∨ s = t ∨ c ≠ d) :
    ∃ σ, Aut σ ∧ incident s a (σ c) ∧ incident t b (σ d) := by
  have up : ∀ a b : Fin 7, ∀ s t : Bool, ∃ u, incident s a u ∧ ∃ v, incident t b v ∧ paley u v := by
    decide +kernel
  have dn : ∀ a b : Fin 7, ∀ s t : Bool, ∃ u, incident s a u ∧ ∃ v, incident t b v ∧ paley v u := by
    decide +kernel
  by_cases e : c = d
  · subst e
    have : ∃ u, incident s a u ∧ incident t b u := by
      rcases h with h | h | h
      · exact exists_between h s t
      · subst h; exact exists_common s a b
      · exact absurd rfl h
    obtain ⟨u, hu, hu'⟩ := this
    obtain ⟨σ, A, rfl⟩ := exists_aut_label c u
    exact ⟨σ, A, hu, hu'⟩
  · rcases paley_total e with k | k
    · obtain ⟨u, hu, v, hv, l⟩ := up a b s t
      obtain ⟨σ, A, rfl, rfl⟩ := exists_aut k l
      exact ⟨σ, A, hu, hv⟩
    · obtain ⟨u, hu, v, hv, l⟩ := dn a b s t
      obtain ⟨σ, A, rfl, rfl⟩ := exists_aut k l
      exact ⟨σ, A, hu, hv⟩

/-- the negative labels reverse all arcs -/
theorem paley_neg : paley (-a) (-b) ↔ paley b a := by revert a b; decide +kernel
theorem incident_neg : incident s (-a) (-b) ↔ incident (!s) a b := by cases s <;> simp [paley_neg]

end Labels
end Seven
