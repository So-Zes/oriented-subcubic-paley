module

public import Draft.Core.LegMove

@[expose] public section

/-!
# Degrees under simultaneous ordinary and run replacements

At a surviving vertex, every surviving neighbour is charged to an old
neighbour. A removed arm belongs to exactly one physical move, whose
other endpoint is fixed. Parallel moves charge the same surviving edge
to either of two old neighbours, leaving one entire slot free.
-/

namespace Seven.MoveFamily

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X)

/-- The old neighbour x which pays for t at the surviving vertex z. -/
def Origin (z t x : ℕ) : Prop :=
  (x=t ∧ t ∉ X ∧ Nb G z t) ∨ ∃ m ∈ F.moves,
    (z=m.left ∧ t=m.right ∧ x=m.first) ∨ (z=m.right ∧ t=m.left ∧ x=m.last)

theorem exists_origin {z t : ℕ} (edge : Nb F.graph z t) : ∃ x, F.Origin z t x := by
  have split : Nb (del G X) z t ∨ Nb (F.moves.image LegMove.old) z t := by
    rcases edge with forward | backwards
    · rcases Finset.mem_union.1 forward with old | new
      · exact Or.inl (Or.inl old)
      · exact Or.inr (Or.inl new)
    · rcases Finset.mem_union.1 backwards with old | new
      · exact Or.inl (Or.inr old)
      · exact Or.inr (Or.inr new)
  rcases split with keep | fwd | back
  · have ht := (Finset.mem_sdiff.1 (supp_del keep.right_mem)).2
    exact ⟨t,Or.inl ⟨rfl,ht,keep.mono del_subset⟩⟩
  · obtain ⟨m,hm,eq⟩ := Finset.mem_image.1 fwd
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact ⟨m.last,Or.inr ⟨m,hm,Or.inr ⟨a.symm,b.symm,rfl⟩⟩⟩
  · obtain ⟨m,hm,eq⟩ := Finset.mem_image.1 back
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact ⟨m.first,Or.inr ⟨m,hm,Or.inl ⟨b.symm,a.symm,rfl⟩⟩⟩

theorem origin_edge {z t x : ℕ} (take : F.Origin z t x) : Nb G z x := by
  rcases take with ⟨rfl,_,h⟩ | ⟨m,hm,⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩⟩
  · exact h
  · exact Nb.of_mem (F.valid m hm).incoming
  · exact Nb.of_mem' (F.valid m hm).outgoing

private theorem used {m : LegMove} {z t x : ℕ}
    (h : (z=m.left ∧ t=m.right ∧ x=m.first) ∨ (z=m.right ∧ t=m.left ∧ x=m.last)) : x ∈ m.arms := by
  rcases h with ⟨_,_,eq⟩ | ⟨_,_,eq⟩ <;> simp [LegMove.arms,eq]

theorem deterministic {z t u x : ℕ} (a : F.Origin z t x) (b : F.Origin z u x) : t = u := by
  rcases a with ⟨x_t,pt,_⟩ | ⟨m,hm,ma⟩ <;> rcases b with ⟨x_u,pu,_⟩ | ⟨m',hn,mb⟩
  · exact x_t.symm.trans x_u
  · exact False.elim (pt (x_t ▸ (F.valid _ hn).removed (used mb)))
  · exact False.elim (pu (x_u ▸ (F.valid _ hm).removed (used ma)))
  · have eq := F.private_arms m hm m' hn x (used ma) (used mb)
    subst m'
    have different := m.apart
    rcases ma with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rcases mb with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> grind

private theorem count {z : ℕ} {B : Finset ℕ} (all : ∀ t ∈ nbs F.graph z, ∃ x ∈ B, F.Origin z t x) :
    (nbs F.graph z).card ≤ B.card := by
  classical
  choose f mem receipt using all
  let assign (t : nbs F.graph z) : B := ⟨f t.val t.property,mem t.val t.property⟩
  apply Finset.card_le_card_of_injective (f:=assign)
  intro t u eq
  have same : f t.val t.property=f u.val u.property := congrArg Subtype.val eq
  exact Subtype.ext (F.deterministic (receipt t.val t.property) (same.symm ▸ receipt u.val u.property))

theorem subcubic (orig : Oriented G) (sc : Subcubic G) (legal : Oriented F.graph) : Subcubic F.graph := by
  intro z
  rw [deg_eq_card_nbs legal]
  apply le_trans (F.count (B := nbs G z) ?_) ((deg_eq_card_nbs orig z) ▸ sc z)
  intro t ht
  obtain ⟨x,h⟩ := F.exists_origin (mem_nbs.1 ht)
  exact ⟨x,mem_nbs.2 (F.origin_edge h),h⟩

private theorem count_spare {z t a b : ℕ} (different : a ≠ b) (first : F.Origin z t a) (second : F.Origin z t b) :
    (nbs F.graph z).card < (nbs G z).card := by
  apply lt_of_le_of_lt (F.count (B := (nbs G z).erase b) ?_) (Finset.card_erase_lt_of_mem (mem_nbs.2 (F.origin_edge second)))
  intro y hy
  obtain ⟨w,h⟩ := F.exists_origin (mem_nbs.1 hy)
  by_cases same : w = b
  · have yt := F.deterministic (same ▸ h) second
    exact ⟨a,Finset.mem_erase.2 ⟨different,mem_nbs.2 (F.origin_edge first)⟩,yt.symm ▸ first⟩
  · exact ⟨w,Finset.mem_erase.2 ⟨same,mem_nbs.2 (F.origin_edge h)⟩,h⟩

/-- The two surviving endpoints of duplicate shore arcs have lost a degree. -/
theorem parallel {m n : LegMove} (hm : m ∈ F.moves) (hn : n ∈ F.moves) (ne : m ≠ n) (eq : m.old = n.old)
    (orig : Oriented G) (legal : Oriented F.graph) :
    deg F.graph m.left < deg G m.left ∧ deg F.graph m.right < deg G m.right := by
  obtain ⟨right,left⟩ := Prod.mk.inj eq
  have af : m.first ≠ n.first := fun e => ne (F.private_arms _ hm _ hn m.first (by simp [LegMove.arms])
    (by simp [LegMove.arms,e]))
  have al : m.last ≠ n.last := fun e => ne (F.private_arms _ hm _ hn m.last (by simp [LegMove.arms])
    (by simp [LegMove.arms,e]))
  simp only [deg_eq_card_nbs legal,deg_eq_card_nbs orig]
  exact ⟨F.count_spare af (Or.inr ⟨m,hm,Or.inl ⟨rfl,rfl,rfl⟩⟩) (Or.inr ⟨n,hn,Or.inl ⟨left,right,rfl⟩⟩),
    F.count_spare al (Or.inr ⟨m,hm,Or.inr ⟨rfl,rfl,rfl⟩⟩) (Or.inr ⟨n,hn,Or.inr ⟨right,left,rfl⟩⟩)⟩

end Seven.MoveFamily
