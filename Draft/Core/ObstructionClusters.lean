module

public import Draft.Core.ClusterReduction

@[expose] public section

/-!
# The obstruction clusters of a finite exterior

Obstructions sharing an arc generate an equivalence relation on the
obstructions actually contained in H. Each class gives the union of its
arcs. These unions are disjoint, cover every obstruction and admit the
finite indexing used in the pin selection.
-/

namespace Seven.ObstructionClusters

open Finset

noncomputable def copies (H : ArcPin.ArcSet) : Finset ArcPin.ArcSet := by
  classical
  exact H.powerset.filter Obstruction

theorem mem_copies {H S : ArcPin.ArcSet} : S ∈ copies H ↔ S ⊆ H ∧ Obstruction S := by
  classical
  simp [copies]

abbrev Member (H : ArcPin.ArcSet) := ↥(copies H)

variable {H : ArcPin.ArcSet}

def Share (s t : Member H) : Prop := ∃ e, e ∈ s.val ∧ e ∈ t.val

abbrev Joined (s t : Member H) := Relation.EqvGen Share s t

noncomputable def carrier (s : Member H) : ArcPin.ArcSet := by
  classical
  exact ((univ : Finset (Member H)).filter (Joined s)).biUnion Subtype.val

theorem mem_carrier {s : Member H} {e : ℕ × ℕ} :
    e ∈ carrier s ↔ ∃ t : Member H, Joined s t ∧ e ∈ t.val := by
  classical
  simp [carrier]

theorem contains (s : Member H) : s.val ⊆ carrier s :=
  fun _ he => mem_carrier.2 ⟨s,.refl s,he⟩

theorem subset (s : Member H) : carrier s ⊆ H := by
  intro e he
  obtain ⟨t,_,inT⟩ := mem_carrier.1 he
  exact (mem_copies.1 t.property).1 inT

theorem equals {s t : Member H} (h : Joined s t) : carrier s = carrier t := by
  ext e
  rw [mem_carrier,mem_carrier]
  constructor
  · rintro ⟨w,sw,edge⟩
    exact ⟨w,.trans _ _ _ (.symm _ _ h) sw,edge⟩
  · rintro ⟨w,tw,edge⟩
    exact ⟨w,.trans _ _ _ h tw,edge⟩

theorem disjoint {s t : Member H} (diff : carrier s ≠ carrier t) : Disjoint (carrier s) (carrier t) := by
  apply disjoint_left.2
  intro e a b
  obtain ⟨u,su,ue⟩ := mem_carrier.1 a
  obtain ⟨v,tv,ve⟩ := mem_carrier.1 b
  have common : Joined u v := .rel u v ⟨e,ue,ve⟩
  exact diff (equals (.trans _ _ _ su (.trans _ _ _ common (.symm _ _ tv))))

noncomputable def classes (H : ArcPin.ArcSet) : Finset ArcPin.ArcSet :=
  (univ : Finset (Member H)).image carrier

noncomputable def index (H : ArcPin.ArcSet) (i : Fin (classes H).card) : ArcPin.ArcSet :=
  ((classes H).equivFin.symm i).val

private theorem member_of_index (i : Fin (classes H).card) : ∃ s : Member H, carrier s = index H i := by
  obtain ⟨s,_,eq⟩ := mem_image.1 ((classes H).equivFin.symm i).property
  exact ⟨s,eq⟩

theorem index_subset (i : Fin (classes H).card) : index H i ⊆ H := by
  obtain ⟨s,eq⟩ := member_of_index i
  exact eq ▸ subset s

theorem index_disjoint : Pairwise fun i j : Fin (classes H).card => Disjoint (index H i) (index H j) := by
  intro i j diff
  have neq : index H i ≠ index H j := fun h => diff ((classes H).equivFin.symm.injective (Subtype.ext h))
  obtain ⟨s,hs⟩ := member_of_index i
  obtain ⟨t,ht⟩ := member_of_index j
  rw [← hs,← ht] at neq ⊢
  exact disjoint neq

theorem index_covers {S : ArcPin.ArcSet} (sub : S ⊆ H) (bad : Obstruction S) :
    ∃ i, S ⊆ index H i := by
  let s : Member H := ⟨S,mem_copies.2 ⟨sub,bad⟩⟩
  let T : classes H := ⟨carrier s,mem_image_of_mem carrier (mem_univ s)⟩
  refine ⟨(classes H).equivFin T, ?_⟩
  simpa only [index,Equiv.symm_apply_apply] using contains s

/-- The support-coincidence part of the overlap classification is needed
only to identify the shape of each canonical class. -/
def CommonSupport (H : ArcPin.ArcSet) : Prop :=
  ∀ (s t : Member H), Share s t → supp s.val = supp t.val

theorem support_of_joined (h : CommonSupport H) {s t : Member H} (path : Joined s t) :
    supp s.val = supp t.val := by
  induction path with
  | rel a b join => exact h a b join
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ left right => exact left.trans right

theorem carrier_support (h : CommonSupport H) (s : Member H) : supp (carrier s) = supp s.val := by
  apply Subset.antisymm _ (supp_mono (contains s))
  intro v hv
  obtain ⟨w,edge | edge⟩ := mem_supp.1 hv
  · obtain ⟨t,path,arc⟩ := mem_carrier.1 edge
    exact (support_of_joined h path).symm ▸ fst_mem_supp arc
  · obtain ⟨t,path,arc⟩ := mem_carrier.1 edge
    exact (support_of_joined h path).symm ▸ snd_mem_supp arc

end Seven.ObstructionClusters
