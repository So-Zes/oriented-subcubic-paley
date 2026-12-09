module

public import Draft.Core.EndRobust

@[expose] public section

/-!
# Four arcs are needed to destroy both ends of a long obstruction

Each end still has a short cycle after erasing one arc. Its intersection
with any set whose removal leaves a girth-five graph consequently has at
least two arcs. The two intersections are disjoint.
-/

namespace Seven.ChainEnds

theorem two_at_end {A L G : Finset (ℕ × ℕ)} (robust : Robust A) (old : A \ L ⊆ G)
    (girth : Girth5 G) : 2 ≤ (A ∩ L).card := by
  by_contra! few
  obtain ⟨e,subset⟩ := Finset.card_le_one_iff_subset_singleton.1 (by omega : (A ∩ L).card ≤ 1)
  apply girth.not_short ((robust.erase_self e).mono ?_)
  intro k hk
  obtain ⟨diff,mem⟩ := Finset.mem_erase.1 hk
  apply old (Finset.mem_sdiff.2 ⟨mem,?_⟩)
  intro cut
  exact diff (Finset.mem_singleton.1 (subset (Finset.mem_inter.2 ⟨mem,cut⟩)))

theorem TwoPieces.four_erasures {S L G : Finset (ℕ × ℕ)} (h : TwoPieces S) (old : S \ L ⊆ G)
    (girth : Girth5 G) : 4 ≤ L.card := by
  obtain ⟨A,asub,B,bsub,apart,⟨_,_,first⟩,_,_,second⟩ := h
  have dis : Disjoint (A ∩ L) (B ∩ L) := by
    apply Finset.disjoint_left.2
    intro e ea eb
    exact Finset.disjoint_left.1 apart (fst_mem_supp (Finset.mem_inter.1 ea).1)
      (fst_mem_supp (Finset.mem_inter.1 eb).1)
  have restricted {T : Finset (ℕ × ℕ)} (i : T ⊆ S) : T \ L ⊆ G :=
    fun _ he => old (Finset.mem_sdiff.2 ⟨i (Finset.mem_sdiff.1 he).1,(Finset.mem_sdiff.1 he).2⟩)
  have left := two_at_end first.robust (restricted asub) girth
  have right := two_at_end second.robust (restricted bsub) girth
  have total := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
    (A ∩ L) ∪ (B ∩ L) ⊆ L)
  rw [Finset.card_union_of_disjoint dis] at total
  omega

end Seven.ChainEnds
