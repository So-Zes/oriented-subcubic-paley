module

public import Draft.Parts.Arcs.Patch

@[expose] public section

/-!
# Completing finite injections on natural vertex names

Only the active vertices of a finite model come with prescribed names.
Unused positions can always be assigned fresh distinct names avoiding
a specified finite set using numbers above the two finite suprema.
-/

namespace Seven

theorem fresh_finite_names {k : ℕ} (g : Fin k → ℕ) (U : Finset (Fin k)) (D : Finset ℕ)
    (inj : Set.InjOn g ↑U) (away : ∀ i ∈ U, g i ∉ D) :
    ∃ f : Fin k → ℕ, Function.Injective f ∧ (∀ i ∈ U, f i = g i) ∧ ∀ i, f i ∉ D := by
  let bound := max (Finset.univ.sup g) (D.sup id)
  have old (i : Fin k) : g i ≤ bound := (Finset.le_sup (f := g) (Finset.mem_univ i)).trans (le_max_left ..)
  have avoid (x : ℕ) (hx : x ∈ D) : x ≤ bound :=
    (Finset.le_sup (f := id) hx).trans (le_max_right ..)
  let f (i : Fin k) := if i ∈ U then g i else bound+1+i.val
  refine ⟨f,?_,fun i hi => ite_eq_left hi,?_⟩
  · intro i j same
    have oi := old i
    have oj := old j
    dsimp only [f] at same
    split_ifs at same with a b b
    · exact inj a b same
    · omega
    · omega
    · exact Fin.ext (by omega)
  · intro i hi
    by_cases mem : i ∈ U
    · exact away i mem (by simpa only [f,ite_eq_left mem] using hi)
    · have late := avoid _ hi
      simp only [f,ite_eq_right mem] at late
      omega

end Seven
