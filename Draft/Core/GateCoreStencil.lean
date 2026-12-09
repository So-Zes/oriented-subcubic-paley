module

public import Draft.Core.GateCoreCopies
public import Draft.Core.GateActualNames

@[expose] public section

/-!
# The numbered gate stencil of an actual elementary cluster

The printed degree-two vertices give exactly its raw tips. Its marked
and paired edge modes are read from the actual move family, so an explicit
table on this numbering is ready for the physical row theorem.
-/

namespace Seven.GateCore

open Finset GateTable

theorem numbered_graph (j : Tag) : (numbers j).toFinset=ren Fin.val (arcs j).toFinset :=
  arcsOf_eq_ren Fin.val (arcs j)

theorem numbered_site {j : Tag} {v : ℕ} (h : v ∈ supp (numbers j).toFinset) :
    ∃ i ∈ supp (arcs j).toFinset, i.val=v := by
  rw [numbered_graph,supp_ren] at h
  exact mem_image.1 h

theorem numbered_degree {j : Tag} {v : Fin 8} (mem : v ∈ supp (arcs j).toFinset) :
    deg (numbers j).toFinset v.val=deg (arcs j).toFinset v := by
  rw [numbered_graph,deg_ren Fin.val_injective.injOn mem]

namespace Printing

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}
    {i : InducedClusters.Index F.graph} (A : Printing (InducedClusters.cluster i))

def place (v : ℕ) := A.name (Fin.ofNat 8 v)

theorem at_index (v : Fin 8) : A.place v.val=A.name v := by simp [place]

noncomputable def stencil : Stencil := ⟨tips A.kind,numbers A.kind,mode F A.place⟩

theorem physical : Physical F A.stencil A.place i := by
  constructor
  · change _ = ren A.place (numbers A.kind).toFinset
    rw [numbered_graph,ren_ren]
    exact (funext A.at_index : A.place ∘ Fin.val=A.name).symm ▸ A.graph
  · intro v hv w hw eq
    obtain ⟨x,hx,rfl⟩ := numbered_site hv
    obtain ⟨y,hy,rfl⟩ := numbered_site hw
    exact congrArg Fin.val (A.injective hx hy ((A.at_index x).symm.trans (eq.trans (A.at_index y))))
  · intro e _
    rfl
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := numbered_site hv
    exact (numbered_degree hz).symm ▸ minimum A.kind z hz
  · intro v hv low
    obtain ⟨z,hz,rfl⟩ := numbered_site hv
    apply List.mem_map.2
    exact ⟨z,List.mem_filter.2 ⟨List.mem_finRange _,decide_eq_true ((numbered_degree hz).symm.trans low)⟩,rfl⟩
  · intro v tip
    obtain ⟨z,hz,rfl⟩ := List.mem_map.1 tip
    have low := of_decide_eq_true (List.mem_filter.1 hz).2
    have mem : z ∈ supp (arcs A.kind).toFinset := deg_pos.1 (by omega)
    refine ⟨?_, (numbered_degree mem).trans low⟩
    change z.val ∈ supp (numbers A.kind).toFinset
    rw [numbered_graph, supp_ren]
    exact mem_image_of_mem _ mem

end Printing

theorem unique_span {H S : ArcPin.ArcSet} (i : InducedClusters.Index H)
    (only : ∀ T ⊆ InducedClusters.cluster i, Obstruction T → T=S) :
    supp (InducedClusters.cluster i)=supp S := by
  obtain ⟨T,sub,obst,span⟩ := InducedClusters.site_witness i
  have inside : T ⊆ InducedClusters.cluster i := fun e he =>
    mem_inside.2 ⟨sub he,span ▸ fst_mem_supp he,span ▸ snd_mem_supp he⟩
  exact (InducedClusters.support i).trans (span.symm.trans (congrArg supp (only T inside obst)))

theorem cluster_unmapped {H : ArcPin.ArcSet} (i : InducedClusters.Index H) (noMap : Stmt.ObstructionNoMap) :
    ¬ Maps (InducedClusters.cluster i) := by
  obtain ⟨T,sub,obst,span⟩ := InducedClusters.site_witness i
  have inside : T ⊆ InducedClusters.cluster i := fun e he =>
    mem_inside.2 ⟨sub he,span ▸ fst_mem_supp he,span ▸ snd_mem_supp he⟩
  rintro ⟨f,h⟩
  exact noMap T obst ⟨f,fun e he => h e (inside he)⟩

theorem cluster_printed {H : ArcPin.ArcSet} (i : InducedClusters.Index H) (noMap : Stmt.ObstructionNoMap)
    (o : Oriented H) (d : Subcubic H)
    (shape : (∃ B : BicliqueFrame (InducedClusters.cluster i), B.sites=InducedClusters.sites i) ∨
      ∃ S ⊆ InducedClusters.cluster i, Obstruction S ∧ (∃ l, PairTable.Shape l ∧ PairTable.Copy l S) ∧
        (∀ T ⊆ InducedClusters.cluster i, Obstruction T → T=S) ∧
        (InducedClusters.cluster i=S ∨ ∃ e, e ∉ S ∧ InducedClusters.cluster i=insert e S)) :
    Nonempty (Printing (InducedClusters.cluster i)) := by
  rcases shape with ⟨B,names⟩ | ⟨S,_,_,⟨l,h,copy⟩,only,closed⟩
  · exact print_biclique B (d.mono (InducedClusters.subset i)) (names.trans (InducedClusters.support i).symm)
      (cluster_unmapped i noMap)
  · exact print_shape h copy (o.mono (InducedClusters.subset i)) (d.mono (InducedClusters.subset i))
      (unique_span i only) closed

end Seven.GateCore
