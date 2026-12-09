module

public import Draft.Core.ThroughExceptional
public import Draft.Core.ThroughDrawing
public import Draft.Core.ThroughPalette
public import Draft.Core.TreeReversal

@[expose] public section

/-!
# Outer neighbours block nonadjacent through sites

On assuming that the first external neighbour is smooth, read the seven
orientation bits. The corresponding verified request supplies exactly
the exterior colours needed by one of the two patch restorations.
-/

namespace Seven.Through
open Colour LimbMasks

variable {n : ℕ} {G : Finset (ℕ × ℕ)} {v s : Fin 5 → ℕ} {p r : ℕ}

variable (lib : Library) (rows : ∀ t : Signs, ∃ a, checked lib t a = true) (frames : Frame.ModelTable)
include rows frames

private theorem contradiction (arm : Arm G v s p r) (h : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (girth : Girth5 G) (sep : NoSharedPentagon G)
    {w : Signs} (draw : Drawing G v s w) : False := by
  obtain ⟨choice,checked⟩ := rows w
  cases choice with
  | ordinary d t =>
    have legal : LegalD d t := of_decide_eq_true (Bool.and_eq_true_iff.1 checked).1
    obtain ⟨f,map,direct,diff⟩ := arm.realize frames h theoremS girth sep d.toFinset t.toFinset
      legal.1 legal.2.1 legal.2.2.1 legal.2.2.2
    obtain ⟨a,x,fit⟩ := ordinary_ext (b := f ∘ ports s p r) checked direct diff
    exact h.bad (draw.restore_six h.graph.oriented arm h.graph girth sep map fit)
  | rim e f =>
    have legal := legal_pair checked
    obtain ⟨g,map,first,last⟩ := arm.rim.realize_two h theoremS girth sep e f legal.1 legal.2
    obtain ⟨a,fit⟩ := rim_ext (b := g ∘ s) checked first last
    exact h.bad (draw.restore_five h.graph.oriented arm.rim map fit)
  | fork =>
    obtain ⟨g,map,ok⟩ := arm.fork h theoremS girth sep
    obtain ⟨a,x,fit⟩ := fork_ext checked ok
    exact h.bad (draw.restore_six h.graph.oriented arm h.graph girth sep map fit)

private theorem forward (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (girth : Girth5 G) (sep : NoSharedPentagon G) {x a b c y t : ℕ}
    (path : PentPath G x a b c y) (yx : (y,x) ∈ G) (xa : (x,a) ∈ G)
    (middle : ThroughAt G a b c) (xt : Nb G x t) (ty : t ≠ y) (ta : t ≠ a) : Blocks G t x := by
  obtain ⟨v,copy,n₀,n₁,n₂,n₃,n₄⟩ := from_path path (Or.inr yx)
  subst x; subst a; subst b; subst c; subst y
  obtain ⟨s,rim⟩ := rim_exists h.graph girth copy
  have star : Star G (v 0) (v 4) (v 1) (s 0) :=
    star_of_three h.graph.oriented (h.graph.cubic _ xt.left_mem).le (copy.1.ne (by decide))
      (rim.chart.patch.outer 4 0).symm (rim.chart.patch.outer 1 0).symm
      (rim.previous 0) (rim.step 0) (rim.port 0)
  have eq := (((star.nb t).1 xt).resolve_left ty).resolve_left ta
  subst t
  by_contra smooth
  obtain ⟨p,r,arm⟩ := rim.smooth_arm h.graph smooth
  obtain ⟨w,draw⟩ := read rim h.graph.oriented xa yx middle
  exact contradiction lib rows frames arm h theoremS girth sep draw

theorem blocks_of_tables (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (girth : Girth5 G) (sep : NoSharedPentagon G) : PentagonBlocks G := by
  intro x a b c y path xy first middle t xt ty ta
  rcases first with ⟨yx,xa⟩ | ⟨ax,xy'⟩
  · exact forward lib rows frames h theoremS girth sep path yx xa middle xt ty ta
  · apply blocks_rev.1
    apply forward lib rows frames h.reversed theoremS (girth5_rev.2 girth) sep.reversed
      (by simpa only [PentPath,nb_rev] using path) (mem_rev'.2 xy') (mem_rev'.2 ax) _ (nb_rev.2 xt) ty ta
    rcases middle with ⟨ab,bc⟩ | ⟨cb,ba⟩
    · exact Or.inr ⟨mem_rev'.2 bc,mem_rev'.2 ab⟩
    · exact Or.inl ⟨mem_rev'.2 ba,mem_rev'.2 cb⟩

end Seven.Through
