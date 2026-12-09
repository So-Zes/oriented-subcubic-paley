module

public import Draft.Parts.Obst.NoMap
public import Draft.Parts.Arcs.Relations
public import Draft.Parts.Arcs.ObsTransport

@[expose] public section

/-!
# The main theorem from Theorem S

`main_theorem_of`: Theorem S (below every order, given the core statement for all orders) and the easy
direction give the characterization for relations on `Fin n`.
-/
namespace Seven.Obst
open Seven

/-- a relation without member of the list among its arcs gives an arc set in ℕ without member of the list -/
theorem free_arcsNat {n : ℕ} {D : Fin n → Fin n → Prop}
    (h : ¬ ∃ S : Finset (Fin n × Fin n), Obstruction S ∧ ∀ e ∈ S, D e.1 e.2) (hn : 0 < n) :
    ∀ S ⊆ arcsNat D, ¬ Obstruction S := by
  intro S hS oS
  apply h
  let g : ℕ → Fin n := fun a => if k : a < n then ⟨a, k⟩ else ⟨0, hn⟩
  have gv : ∀ a (k : a < n), g a = ⟨a, k⟩ := fun a k => dite_eq_left k
  have lt : ∀ a ∈ supp S, a < n := by
    intro a ha
    obtain ⟨b, hb⟩ := mem_supp.1 ha
    rcases hb with hb | hb
    · obtain ⟨h1, -, -⟩ := mem_arcsNat.1 (hS hb); exact h1
    · obtain ⟨-, h2, -⟩ := mem_arcsNat.1 (hS hb); exact h2
  have inj : Set.InjOn g (supp S : Set ℕ) := by
    intro a ha b hb e
    have := congrArg Fin.val e
    rwa [gv a (lt a ha), gv b (lt b hb)] at this
  refine ⟨ren g S, oS.ren inj, fun e he => ?_⟩
  obtain ⟨⟨a1, a2⟩, ha, rfl⟩ := mem_ren.1 he
  obtain ⟨h1, h2, d⟩ := mem_arcsNat.1 (hS ha)
  show D (g a1) (g a2)
  rw [gv a1 h1, gv a2 h2]; exact d

theorem main_theorem_of (S : Stmt.ObstructionTheorem) (core : Stmt.CoreAll) : Stmt.MainTheorem := by
  intro n D asym val
  constructor
  · rintro ⟨f, hf⟩ ⟨T, oT, hT⟩
    exact obstruction_no_map oT ((maps_arcsRel.2 ⟨f, hf⟩).mono fun e he => mem_arcsRel.2 (hT e he))
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨Fin.elim0, fun u => u.elim0⟩
    · exact maps_arcsNat.1 (S _ (core _) _ (oriented_arcsNat asym) (subcubic_arcsNat asym val)
        (Nat.lt_succ_self _) (free_arcsNat h hn))

end Seven.Obst
