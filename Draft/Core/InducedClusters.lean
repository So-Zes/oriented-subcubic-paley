module

public import Draft.Core.ClusterShape

@[expose] public section

/-!
# The induced clusters used by the gates

Index a cluster by the support of any obstruction in the exterior. The
induced graph on that support includes the possible edge joining the two
thin tips. Distinct indices have disjoint vertex sets, and each multiple
cluster is the full six-vertex complete bipartite graph.
-/

namespace Seven.InducedClusters

open Finset

variable {H G : ArcPin.ArcSet}

noncomputable def shores (H : ArcPin.ArcSet) : Finset (Finset ℕ) := (ObstructionClusters.copies H).image supp

abbrev Index (H : ArcPin.ArcSet) := Fin (shores H).card

noncomputable def sites (i : Index H) : Finset ℕ := ((shores H).equivFin.symm i).val

noncomputable def cluster (i : Index H) : ArcPin.ArcSet := inside H (sites i)

theorem subset (i : Index H) : cluster i ⊆ H := inside_subset

theorem site_witness (i : Index H) : ∃ S ⊆ H, Obstruction S ∧ supp S = sites i := by
  obtain ⟨S,found,same⟩ := mem_image.1 ((shores H).equivFin.symm i).property
  obtain ⟨sub,bad⟩ := ObstructionClusters.mem_copies.1 found
  exact ⟨S,sub,bad,same⟩

theorem covered {S : ArcPin.ArcSet} (sub : S ⊆ H) (bad : Obstruction S) : ∃ i : Index H, S ⊆ cluster i := by
  let X : shores H := ⟨supp S,mem_image_of_mem supp (ObstructionClusters.mem_copies.2 ⟨sub,bad⟩)⟩
  let i := (shores H).equivFin X
  have span : sites i = supp S := by simp [sites,i,X]
  exact ⟨i,fun _ he => mem_inside.2 ⟨sub he,span.symm ▸ fst_mem_supp he,span.symm ▸ snd_mem_supp he⟩⟩

theorem support (i : Index H) : supp (cluster i) = sites i := by
  obtain ⟨S,sub,_,span⟩ := site_witness i
  have inc : S ⊆ cluster i := fun _ he => mem_inside.2 ⟨sub he,span ▸ fst_mem_supp he,span ▸ snd_mem_supp he⟩
  exact Subset.antisymm (supp_inside.trans inter_subset_right) (span ▸ supp_mono inc)

def SameSupport (H : ArcPin.ArcSet) : Prop :=
  ∀ S ⊆ H, Obstruction S → ∀ T ⊆ H, Obstruction T → ∀ v ∈ supp S, v ∈ supp T → supp S = supp T

theorem sameSupport {n} (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (noMap : Stmt.ObstructionNoMap) (attach : ObstructionAttachment) (tips : ObstructionTipSquare)
    (o : Oriented H) (d : Subcubic H) (small : (supp H).card < (supp G).card) : SameSupport H :=
  fun _ sH first _ tH second _ vS vT => h.common_support_at_vertex theoremS noMap attach tips o d small
    first second sH tH vS vT

theorem sites_disjoint (same : SameSupport H) : Pairwise fun i j : Index H => Disjoint (sites i) (sites j) := by
  intro i j distinct
  obtain ⟨S,sH,bS,sI⟩ := site_witness i
  obtain ⟨T,tH,bT,tJ⟩ := site_witness j
  apply disjoint_left.2
  intro v vi vj
  have eq := same S sH bS T tH bT v (sI.symm ▸ vi) (tJ.symm ▸ vj)
  exact distinct ((shores H).equivFin.symm.injective (Subtype.ext (sI.symm.trans (eq.trans tJ))))

theorem disjoint (same : SameSupport H) : Pairwise fun i j : Index H => Disjoint (cluster i) (cluster j) := by
  intro i j ne
  apply disjoint_left.2
  intro e ei ej
  exact disjoint_left.1 (sites_disjoint same ne) (mem_inside.1 ei).2.1 (mem_inside.1 ej).2.1

/-- The geometry seen by a gate, including the unused closing arc in a
single-obstruction necklace. -/
theorem shape (same : SameSupport H) (noMap : Stmt.ObstructionNoMap) (attach : ObstructionAttachment)
    (tips : ObstructionTipSquare) (o : Oriented H) (d : Subcubic H) (i : Index H) :
    (∃ S, Obstruction S ∧ S ⊆ cluster i ∧ (∀ T ⊆ cluster i, Obstruction T → T = S) ∧
      (cluster i = S ∨ ∃ e, e ∉ S ∧ cluster i = insert e S ∧ cut H (sites i) = ∅)) ∨
    ∃ B : BicliqueFrame (cluster i), B.sites = sites i ∧ cut H (sites i) = ∅ := by
  classical
  obtain ⟨S,sH,bS,span⟩ := site_witness i
  have sC : S ⊆ cluster i := fun _ he => mem_inside.2 ⟨sH he,span ▸ fst_mem_supp he,span ▸ snd_mem_supp he⟩
  by_cases unique : ∀ T ⊆ cluster i, Obstruction T → T = S
  · refine Or.inl ⟨S,bS,sC,unique,?_⟩
    change inside H (sites i) = S ∨ ∃ e, e ∉ S ∧ inside H (sites i) = insert e S ∧ cut H (sites i) = ∅
    rw [← span]
    exact Completion.inside_shore attach bS sH o d
  · push Not at unique
    obtain ⟨T,tC,bT,ne⟩ := unique
    have tH := tC.trans (subset i)
    have inhabited : T.Nonempty := by
      apply nonempty_iff_ne_empty.2
      intro empty
      apply noMap T bT
      rw [empty]
      exact ⟨fun _ => 0,fun _ h => (notMem_empty _ h).elim⟩
    obtain ⟨e,he⟩ := inhabited
    have tS := same S sH bS T tH bT e.1 (span.symm ▸ (mem_inside.1 (tC he)).2.1) (fst_mem_supp he)
    obtain ⟨B,fs,zero⟩ := obstruction_biclique noMap attach tips o d bS bT sH tH tS ne.symm
    right
    change ∃ B : BicliqueFrame (inside H (sites i)), B.sites = sites i ∧ cut H (sites i) = ∅
    rw [← span]
    exact ⟨B,fs,zero⟩

end Seven.InducedClusters
