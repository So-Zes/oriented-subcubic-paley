module

public import Draft.Core.ClosedComponent
public import Draft.Core.SmoothFamily

@[expose] public section

/-!
# Smoothing the four exterior arms of a tree of order two

The four neighbours of an adjacent pair are distinct, and no two are
adjacent at girth five. At a closed pair they are all smooth at their
respective sites. Their other two neighbours lie outside the six deleted
vertices even when several arms share those outside neighbours.
-/

namespace Seven

structure TwoTreeClaw (G : Finset (ℕ × ℕ)) where
  site : Bool → ℕ
  arm : Bool × Bool → ℕ
  stars : ∀ i, Star G (site i) (site (!i)) (arm (i,false)) (arm (i,true))
  smooth : ∀ i j, ¬ Blocks G (arm (i,j)) (site i)

namespace TwoTreeClaw
variable {G : Finset (ℕ × ℕ)} (p : TwoTreeClaw G)

def arms := Finset.univ.image p.arm

def deleted := (Finset.univ.image p.site) ∪ p.arms

theorem edge (i : Bool) : Nb G (p.site i) (p.site (!i)) := (p.stars i).nb₁

theorem contact (i j : Bool) : Nb G (p.site i) (p.arm (i,j)) := by
  cases j
  · exact (p.stars i).nb₂
  · exact (p.stars i).nb₃

theorem site_inj (o : Oriented G) : Function.Injective p.site := by
  have ne := o.ne_of_nb (p.edge false)
  intro a b eq
  cases a <;> cases b <;> first | rfl | exact False.elim (ne eq) | exact False.elim (ne eq.symm)

theorem site_arm (o : Oriented G) (i b j : Bool) : p.site b ≠ p.arm (i,j) := by
  by_cases h : b = i
  · subst b
    exact o.ne_of_nb (p.contact i j)
  · obtain rfl : b = !i := Bool.eq_not_of_ne h
    cases j
    · exact (p.stars i).ab
    · exact (p.stars i).ac

theorem only_site (g : Girth5 G) {i b j : Bool} (other : Nb G (p.arm (i,j)) (p.site b)) : b = i := by
  by_contra ne
  have h := Bool.eq_not_of_ne ne
  exact g.three _ _ _ (p.contact i j) other (h ▸ p.edge i)

theorem arm_inj (g : Girth5 G) : Function.Injective p.arm := by
  rintro ⟨i,j⟩ ⟨b,t⟩ eq
  have own : b=i := p.only_site g (eq ▸ (p.contact b t).symm)
  subst b
  have dist := (p.stars i).bc
  cases j <;> cases t <;> first | rfl | exact False.elim (dist eq) | exact False.elim (dist eq.symm)

theorem no_arm_edge (o : Oriented G) (g : Girth5 G) (a b : Bool × Bool) : ¬ Nb G (p.arm a) (p.arm b) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨t,k⟩ := b
  intro edge
  by_cases eq : i = t
  · subst t
    exact g.three _ _ _ (p.contact i j) edge (p.contact i k)
  · have other : t = !i := Bool.eq_not_of_ne (Ne.symm eq)
    exact g.four (p.site i) (p.site t) (p.arm (t,k)) (p.arm (i,j))
      (p.site_arm o t i k) (p.site_arm o i t j) (other ▸ p.edge i)
      (p.contact t k) edge.symm (p.contact i j).symm

theorem arm_mem (e : Bool × Bool) : p.arm e ∈ p.arms := Finset.mem_image_of_mem _ (Finset.mem_univ e)

theorem site_mem (i : Bool) : p.site i ∈ p.deleted :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem subset_support : p.deleted ⊆ supp G := by
  intro x hx
  rcases Finset.mem_union.1 hx with site | arm
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 site
    exact (p.edge i).left_mem
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.1 arm
    exact (p.contact i j).right_mem

/-- Labels of the legs are indexed by physical vertices, as required by the
simultaneous smoothing API. -/
noncomputable def parent (a : ℕ) : Bool := (Function.invFun p.arm a).1

theorem parent_arm (g : Girth5 G) (i j : Bool) : p.parent (p.arm (i,j)) = i :=
  congrArg Prod.fst (Function.leftInverse_invFun (p.arm_inj g) (i,j))

structure Surgery where
  family : SmoothFamily G p.deleted
  all_arms : family.arms = p.arms
  legs : ∀ i j, let a := p.arm (i,j)
    Star G a (p.site i) (family.left a) (family.right a)

theorem surgery (g : C4C G) (girth : Girth5 G) : Nonempty p.Surgery := by
  have choice (a : ℕ) : ∃ l r, a ∈ p.arms →
      Star G a (p.site (p.parent a)) l r ∧ (l,a) ∈ G ∧ (a,r) ∈ G := by
    by_cases ha : a ∈ p.arms
    · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.1 ha
      have inc := (p.contact i j).symm
      obtain ⟨l,r,st⟩ := exists_star₁ g.oriented (g.cubic _ inc.left_mem) inc
      obtain ⟨d,first,second⟩ := (st.not_blocks_iff g.oriented).1 (p.smooth i j)
      rw [p.parent_arm girth]
      cases d
      · exact ⟨l,r,fun _ => ⟨st,first,second⟩⟩
      · exact ⟨r,l,fun _ => ⟨st.swap,second,first⟩⟩
    · exact ⟨0,0,fun bad => (ha bad).elim⟩
  choose l r data using choice
  have outside {a w : ℕ} (ha : a ∈ p.arms) (nb : Nb G a w) (ne : p.site (p.parent a) ≠ w) : w ∉ p.deleted := by
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.1 ha
    rw [p.parent_arm girth] at ne
    intro hw
    rcases Finset.mem_union.1 hw with site | arm
    · obtain ⟨b,_,rfl⟩ := Finset.mem_image.1 site
      exact ne (congrArg p.site (p.only_site girth nb).symm)
    · obtain ⟨e,_,rfl⟩ := Finset.mem_image.1 arm
      exact p.no_arm_edge g.oriented girth _ _ nb
  let fam : SmoothFamily G p.deleted := {
    arms := p.arms, left := l, right := r, removed := Finset.subset_union_right
    left_out := fun a ha => outside ha (data a ha).1.nb₂ (data a ha).1.ab
    right_out := fun a ha => outside ha (data a ha).1.nb₃ (data a ha).1.ac
    incoming := fun a ha => (data a ha).2.1, outgoing := fun a ha => (data a ha).2.2 }
  refine ⟨fam,rfl,fun i j => ?_⟩
  simpa only [p.parent_arm girth] using (data _ (p.arm_mem (i,j))).1

end TwoTreeClaw
end Seven
