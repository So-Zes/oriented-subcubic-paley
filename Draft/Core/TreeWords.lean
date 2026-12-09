module

public import Draft.Core.SeparatedCaps
public import Draft.Core.DoubleChain
public import Draft.Core.SignedTree

@[expose] public section

/-!
# A signed-tree exception is a bounded graph or a square word

If the two remote caps have no edge between them in the spanning
obstruction, the edge joining the new centres must be the missing arc.
Splitting and peeling the two centres then gives a square word on the
whole old exterior, for arbitrary directions at their four spokes.
-/

namespace Seven
open SquareChain

def BoundedTreeCompletion (J : Finset (ℕ × ℕ)) : Prop :=
  ∃ S, ((∃ l, PairTable.Shape l ∧ PairTable.Copy l S) ∨ ShortPair S) ∧
    (J=S ∨ ∃ e ∉ S, J=insert e S)

namespace EdgeClosure

variable {G J S : Finset (ℕ × ℕ)} {X : Finset ℕ} {z w : ℕ} {e : ℕ × ℕ}

theorem third_arc (m : EdgeClosure G J (supp G \ X) z w) (eq : J=insert e S)
    (absent : ¬Nb S z w) : e=(z,w) ∨ e=(w,z) := by
  have central := m.centre
  rw [eq] at central
  rcases central with k | k
  · exact Or.inl ((Finset.mem_insert.1 k).resolve_right fun h => absent (Or.inl h)).symm
  · exact Or.inr ((Finset.mem_insert.1 k).resolve_right fun h => absent (Or.inr h)).symm

theorem old_after_centres (m : EdgeClosure G J (supp G \ X) z w) (sub : X ⊆ supp G)
    (eq : J=insert e S) (special : e=(z,w) ∨ e=(w,z)) :
    del (del S {z}) {w} = del G X := by
  rw [← Finset.sdiff_sdiff_eq_self sub,← inside_eq_del,← m.old_arcs]
  ext d
  constructor
  · intro h
    obtain ⟨h',aw,bw⟩ := mem_del.1 h
    obtain ⟨edge,az,bz⟩ := mem_del.1 h'
    have inJ : d ∈ J := eq ▸ Finset.mem_insert_of_mem edge
    have old {v : ℕ} (hv : v ∈ supp J) (nz : v ∉ ({z} : Finset ℕ)) (nw : v ∉ ({w} : Finset ℕ)) :
        v ∈ supp G \ X := by
      rw [m.support,Finset.mem_insert,Finset.mem_insert] at hv
      simp only [Finset.mem_singleton] at nz nw
      exact (hv.resolve_left nz).resolve_left nw
    exact mem_inside.2 ⟨inJ,old (fst_mem_supp inJ) az aw,old (snd_mem_supp inJ) bz bw⟩
  · intro h
    obtain ⟨edge,a,b⟩ := mem_inside.1 h
    rw [eq] at edge
    have nz {v : ℕ} (h : v ∈ supp G \ X) : v ∉ ({z} : Finset ℕ) :=
      fun l => m.fresh_z (Finset.mem_singleton.1 l ▸ h)
    have nw {v : ℕ} (h : v ∈ supp G \ X) : v ∉ ({w} : Finset ℕ) :=
      fun l => m.fresh_w (Finset.mem_singleton.1 l ▸ h)
    have old := (Finset.mem_insert.1 edge).resolve_left fun de => by
      rcases special with es | es
      · exact nz a (Finset.mem_singleton.2 (congrArg Prod.fst (de.trans es)))
      · exact nw a (Finset.mem_singleton.2 (congrArg Prod.fst (de.trans es)))
    exact mem_del.2 ⟨mem_del.2 ⟨old,nz a,nz b⟩,nw a,nw b⟩

end EdgeClosure

namespace DoublePatch

variable {G : Finset (ℕ × ℕ)} {X : Finset ℕ} (P : DoublePatch G X) (o : Fin 32)

private theorem arcs_model : ∀ s : Fin 32,
    Nb (SignedTree.model s) 4 0 ∧ Nb (SignedTree.model s) 4 1 ∧
    Nb (SignedTree.model s) 5 2 ∧ Nb (SignedTree.model s) 5 3 := by decide +kernel

theorem tree_stars (m : EdgeClosure G (P.tree o) (supp G \ X) P.z P.w) :
    Star (P.tree o) P.z (P.ends 0) (P.ends 1) P.w ∧ Star (P.tree o) P.w (P.ends 2) (P.ends 3) P.z := by
  obtain ⟨pz,qz,uw,vw⟩ := arcs_model o
  have lift {a b : Fin 6} (h : Nb (SignedTree.model o) a b) :
      Nb (P.tree o) (P.treeNames a) (P.treeNames b) :=
    (h.ren (g := P.treeNames)).mono Finset.subset_union_right
  exact ⟨star_of_three m.oriented (m.cubic P.z m.centre.left_mem).le (P.ends.injective.ne (by decide +kernel))
    (P.end_ne_w 0) (P.end_ne_w 1) (lift pz) (lift qz) m.centre,
    star_of_three m.oriented (m.cubic P.w m.centre.right_mem).le (P.ends.injective.ne (by decide +kernel))
    (P.end_ne_z 2) (P.end_ne_z 3) (lift uw) (lift vw) m.centre.symm⟩

private theorem split_word {S : Finset (ℕ × ℕ)} {e : ℕ × ℕ}
    (m : EdgeClosure G (P.tree o) (supp G \ X) P.z P.w) (pivot : BetaPivot) (bad : Obstruction S)
    (sub : X ⊆ supp G) (eq : P.tree o=insert e S) (none : ¬ Nb S P.z P.w) :
    ∃ k, Word k (del G X) (P.ends 2) (P.ends 3) (P.ends 0) (P.ends 1) := by
  have special := m.third_arc eq none
  have inc : S ⊆ P.tree o := eq ▸ Finset.subset_insert ..
  have same {a b} (bz : b ≠ P.z) (bw : b ≠ P.w) (edge : Nb (P.tree o) a b) : Nb S a b := by
    rw [eq] at edge
    rcases edge with k | k
    · exact Or.inl ((Finset.mem_insert.1 k).resolve_left fun de => special.elim
        (fun eq => bw (congrArg Prod.snd (de.trans eq))) (fun eq => bz (congrArg Prod.snd (de.trans eq))))
    · exact Or.inr ((Finset.mem_insert.1 k).resolve_left fun de => special.elim
        (fun eq => bz (congrArg Prod.fst (de.trans eq))) (fun eq => bw (congrArg Prod.fst (de.trans eq))))
  have ⟨s,t⟩ := P.tree_stars o m
  have zN (v) : Nb S P.z v ↔ v=P.ends 0 ∨ v=P.ends 1 := by
    refine ⟨fun h => ?_,fun k => ?_⟩
    · rcases (s.nb v).1 (h.mono inc) with a | b | rfl
      · exact Or.inl a
      · exact Or.inr b
      · exact (none h).elim
    · rcases k with rfl | rfl
      · exact same (P.end_ne_z 0) (P.end_ne_w 0) s.nb₁
      · exact same (P.end_ne_z 1) (P.end_ne_w 1) s.nb₂
  have wN (v) : Nb S P.w v ↔ v=P.ends 2 ∨ v=P.ends 3 := by
    refine ⟨fun h => ?_,fun k => ?_⟩
    · rcases (t.nb v).1 (h.mono inc) with a | b | rfl
      · exact Or.inl a
      · exact Or.inr b
      · exact (none h.symm).elim
    · rcases k with rfl | rfl
      · exact same (P.end_ne_z 2) (P.end_ne_w 2) t.nb₁
      · exact same (P.end_ne_z 3) (P.end_ne_w 3) t.nb₂
  obtain ⟨k,word⟩ := word_of_two_sites pivot bad (P.ends.injective.ne (by decide +kernel)) P.zw
    (P.end_ne_w 0).symm (P.end_ne_w 1).symm (P.end_ne_z 2) zN wN
  exact ⟨k,m.old_after_centres sub eq special ▸ word⟩

theorem tree_families {n : ℕ} (h : CoreFailure n G) (smaller : Stmt.ObstructionTheorem)
    (sound : Stmt.ObstructionNoMap) (bound : ObstructionAttachment) (pivot : BetaPivot)
    (sub : X ⊆ supp G) (large : 3 ≤ X.card) (room : X.card+3 ≤ (supp G).card) (four : (cut G X).card=4) :
    Maps (P.tree o) ∨ BoundedTreeCompletion (P.tree o) ∨
      ∃ k, Word k (del G X) (P.ends 2) (P.ends 3) (P.ends 0) (P.ends 1) := by
  have m := P.tree_closure o h.graph sub (by omega) room four
  have size := Finset.card_sdiff_add_card_eq_card sub
  rcases m.maps_or_completion h smaller sound bound sub large (by omega) four with map | obstruction | missing
  · exact Or.inl map
  · rcases obstruction_parts obstruction with small | pair
    · exact Or.inr (Or.inl ⟨_,Or.inl small,Or.inl rfl⟩)
    · rcases pair.separate with short | far
      · exact Or.inr (Or.inl ⟨_,Or.inr short,Or.inl rfl⟩)
      · exact (far.no_centre_edge m h.graph sub (by omega) Finset.Subset.rfl m.centre).elim
  · obtain ⟨S,e,bad,absent,eq,_⟩ := missing
    have inc : S ⊆ P.tree o := eq ▸ Finset.subset_insert ..
    have finish (short : (∃ l, PairTable.Shape l ∧ PairTable.Copy l S) ∨ ShortPair S) :
        BoundedTreeCompletion (P.tree o) := ⟨S,short,Or.inr ⟨e,absent,eq⟩⟩
    rcases obstruction_parts bad with small | pair
    · exact Or.inr (Or.inl (finish (Or.inl small)))
    · rcases pair.separate with short | far
      · exact Or.inr (Or.inl (finish (Or.inr short)))
      · exact Or.inr (Or.inr (P.split_word o m pivot bad sub eq (far.no_centre_edge m h.graph sub (by omega) inc)))

end DoublePatch
end Seven
