module

public import Draft.Core.PinEffectiveness
public import Draft.Parts.Arcs.Chains

@[expose] public section

/-!
# Naming the two neighbours in the obstruction pivot

Every forcing half is oriented. When two halves are closed, the equality
half has no arc between the shared names, so the union is oriented as well.
This gives the degree hypothesis in the directed pivot from the two allowed
neighbours in the pin and four-pole reductions.
-/

namespace Seven

variable {V : Type*} [DecidableEq V]

private theorem attach_oriented {A B : Finset (V × V)} (old : Oriented A)
    (new : Oriented B) (fresh : ∀ a b, (a,b) ∈ B → a ∉ supp A ∨ b ∉ supp A) :
    Oriented (A ∪ B) := by
  refine oriented_union.2 ⟨old,new,fun a b edge back => ?_⟩
  exact (fresh b a back).elim (fun h => h (right_mem_supp edge)) (fun h => h (left_mem_supp edge))

private theorem oriented_half {A : Finset (V × V)} {k x y} (half : Forces k A x y) : Oriented A := by
  induction half with
  | alpha h =>
    intro u v uv vu
    simp only [Finset.mem_singleton,Prod.mk.injEq] at uv vu
    exact h (uv.1.symm.trans vu.2)
  | beta h =>
    intro u v uv vu
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true] at h
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at uv vu
    grind
  | gamma h =>
    intro u v uv vu
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true] at h
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at uv vu
    grind
  | @square s A a b x y h hx hy _ ih =>
    have ha := h.left_mem
    have hb := h.right_mem
    have parts (u v) (e : (u,v) ∈ Seven.square s a b x y) :
        if s then u ∈ supp A ∧ v ∉ supp A else u ∉ supp A ∧ v ∈ supp A := by
      cases s <;> simp only [Seven.square,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,
        Finset.mem_singleton,Prod.mk.injEq] at e ⊢ <;> grind
    apply attach_oriented ih
    · intro u v edge back
      have p := parts u v edge
      have q := parts v u back
      cases s <;> simp_all
    · intro u v edge
      have p := parts u v edge
      cases s <;> simp_all
  | @join A a b x y h hx hy xy ih =>
    have ha := h.left_mem
    have hb := h.right_mem
    apply attach_oriented ih
    · intro u v edge back
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at edge back
      grind
    · intro u v edge
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at edge
      grind
  | swap h ih => exact ih

private theorem oriented_sporadic :
    ∀ l ∈ sporadic, ∀ u v : Fin 8, (u,v) ∈ l → (v,u) ∉ l := by
  decide +kernel

theorem Obstruction.oriented_graph {S : Finset (V × V)} (ob : Obstruction S) : Oriented S := by
  cases ob with
  | @chain A B x y p q meet =>
    refine oriented_union.2 ⟨oriented_half p,oriented_half q,fun a b h k => ?_⟩
    have seam (v) (m : v ∈ supp A) (n : v ∈ supp B) : v = x ∨ v = y := by
      have inBoth := Finset.mem_inter.2 ⟨m,n⟩
      rwa [meet,Finset.mem_insert,Finset.mem_singleton] at inBoth
    have va := seam a (left_mem_supp h) (right_mem_supp k)
    have vb := seam b (right_mem_supp h) (left_mem_supp k)
    have diff := (oriented_half p).ne h
    have forbidden := (forces_inv q).nadj rfl
    rcases va with rfl | rfl <;> rcases vb with rfl | rfl
    · exact diff rfl
    · exact forbidden (Or.inr k)
    · exact forbidden (Or.inl k)
    · exact diff rfl
  | sporadic l hl g hg =>
    rw [arcsOf_eq_ren]
    exact Oriented.ren (fun a b h k => oriented_sporadic l hl a b (by simpa using h) (by simpa using k)) hg
  | sporadicRev l hl g hg =>
    have swap : (l.map Prod.swap).toFinset = Seven.rev l.toFinset := by ext e; simp [Seven.rev]
    rw [arcsOf_eq_ren,swap]
    have ori : Oriented l.toFinset :=
      fun a b h k => oriented_sporadic l hl a b (by simpa using h) (by simpa using k)
    exact (oriented_rev.2 ori).ren (by rwa [supp_rev])

/-- The directed degree-two statement from the S2 library. -/
def DirectedObstructionPivot : Prop :=
  ∀ {S : Finset (ℕ × ℕ)} {z : ℕ}, Obstruction S → Oriented S → z ∈ supp S → deg S z ≤ 2 →
    ∃ u v, (u,z) ∈ S ∧ (z,v) ∈ S ∧ Forces true (del S {z}) u v

theorem DirectedObstructionPivot.named (pivot : DirectedObstructionPivot) : BetaPivot := by
  intro S bad z hz a b ab only
  have oriented := bad.oriented_graph
  have bound : nbs S z ⊆ {a,b} := by
    intro w hw
    simpa only [Finset.mem_insert,Finset.mem_singleton] using only w (mem_nbs.1 hw)
  have degTwo : deg S z ≤ 2 := by
    rw [deg_eq_card_nbs oriented]
    simpa only [Finset.card_pair ab] using Finset.card_le_card bound
  obtain ⟨u,v,first,last,force⟩ := pivot bad oriented hz degTwo
  have hu := only u (Or.inr first)
  have hv := only v (Or.inl last)
  have distinct := force.ne
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (distinct rfl).elim
  · exact force
  · exact force.swap
  · exact (distinct rfl).elim

/-- The S2 vertex pivot also supplies the reclosure for the critical chain. -/
theorem DirectedObstructionPivot.reclose (pivot : DirectedObstructionPivot) : RecloseBeta :=
  pivot.named.reclose

end Seven
