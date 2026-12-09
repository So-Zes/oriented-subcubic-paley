module

public import Draft.Core.GateCoreNames
public import Draft.Core.BicliquePins

@[expose] public section

/-!
# Giving all elementary physical clusters their directed standard names

An extra edge in a single cluster uses the two available thin endpoints.
The six-site case supplies its nine actual directions; a mappable direction
row is excluded by the obstruction in this cluster.
-/

namespace Seven.GateCore

open Finset PairTable

structure Printing (C : ArcPin.ArcSet) where
  kind : Tag
  name : Fin 8 → ℕ
  injective : Set.InjOn name ↑(supp (arcs kind).toFinset)
  graph : C=ren name (arcs kind).toFinset

private theorem print_copy {l : List Edge} (c : SignedCopy l) {C : ArcPin.ArcSet} {f : Fin 8 → ℕ}
    (inj : Set.InjOn f ↑(supp l.toFinset)) (layout : C=ren f l.toFinset) : Nonempty (Printing C) := by
  obtain ⟨j,p,ind,exactEdges⟩ := c
  have active {v : Fin 8} (hv : v ∈ supp (arcs j).toFinset) : p v ∈ supp l.toFinset := by
    rw [←exactEdges,supp_ren]
    exact mem_image_of_mem _ hv
  exact ⟨⟨j,f ∘ p,fun _ a _ b eq => ind (inj (active a) (active b) eq),by
    rw [←ren_ren,exactEdges,layout]⟩⟩

set_option maxRecDepth 10000 in
theorem minimum : ∀ (j : Tag) (v : Fin 8), v ∈ supp (arcs j).toFinset → 2≤deg (arcs j).toFinset v := by
  decide +kernel

private theorem shape_min {l : List Edge} (h : Shape l) {v : Fin 8} (mem : v ∈ supp l.toFinset) :
    2≤deg l.toFinset v := by
  obtain ⟨j,p,ind,exactEdges⟩ := shape_copy h
  rw [←exactEdges,supp_ren] at mem
  obtain ⟨k,hk,rfl⟩ := mem_image.1 mem
  rw [←exactEdges,deg_ren ind.injOn hk]
  exact minimum j k hk

theorem print_shape {l : List Edge} {S C : ArcPin.ArcSet} (shape : Shape l) (copy : Copy l S)
    (o : Oriented C) (d : Subcubic C) (span : supp C=supp S)
    (closed : C=S ∨ ∃ e, e ∉ S ∧ C=insert e S) : Nonempty (Printing C) := by
  obtain ⟨f,inj,copy⟩ := copy
  rw [arcsOf_eq_ren] at copy
  rcases closed with rfl | ⟨⟨u,v⟩,fresh,closure⟩
  · exact print_copy (shape_copy shape) inj copy
  have edge : (u,v) ∈ C := closure.symm ▸ mem_insert_self ..
  have included : S ⊆ C := closure.symm ▸ subset_insert ..
  have lift {w : ℕ} (hw : w ∈ supp C) : ∃ z ∈ supp l.toFinset, f z=w := by
    rw [span,copy,supp_ren] at hw
    exact mem_image.1 hw
  obtain ⟨x,hx,rfl⟩ := lift (fst_mem_supp edge)
  obtain ⟨y,hy,rfl⟩ := lift (snd_mem_supp edge)
  have dx := d (f x)
  have dy := d (f y)
  rw [closure,deg_insert fresh,copy,deg_ren inj hx] at dx
  rw [closure,deg_insert fresh,copy,deg_ren inj hy] at dy
  have different := o.ne edge
  have diff : x≠y := fun eq => different (congrArg f eq)
  simp [different,different.symm] at dx dy
  have xMin := shape_min shape hx
  have yMin := shape_min shape hy
  have inc {p q : Fin 8} (h : (p,q) ∈ l) : (f p,f q) ∈ S :=
    copy.symm ▸ map_mem_ren (List.mem_toFinset.2 h)
  have equivalent := necklace_copy shape (by omega : deg l.toFinset x=2)
    (by omega : deg l.toFinset y=2) diff (fun old => fresh (inc old))
    (fun back => o _ _ edge (included (inc back)))
  have full : supp (insert (x,y) l.toFinset)=supp l.toFinset := by
    simp [supp_insert,hx,hy]
  apply print_copy equivalent
  · simpa only [List.toFinset_cons,full] using inj
  · simpa only [List.toFinset_cons,ren_insert,←copy] using closure

set_option maxRecDepth 10000 in
private theorem biclique_rows : ∀ m : BicliqueTable.Mask, bicliqueTest m=true := by decide +kernel

private theorem biclique_edges (m : BicliqueTable.Mask) :
    (bicliqueList m).toFinset=ren (Fin.castAdd 2) (BicliqueTable.model m) := by
  ext e
  simp [bicliqueList,BicliqueTable.model,ren]

theorem print_biclique {C : ArcPin.ArcSet} (B : BicliqueFrame C) (d : Subcubic C)
    (support : B.sites=supp C) (unmapped : ¬ Maps C) : Nonempty (Printing C) := by
  let m := B.mask
  have old : ren B.name (BicliqueTable.model m)=C := B.decoded d support
  have checked := (Bool.or_eq_true_iff.1 (biclique_rows m)).resolve_left (fun yes =>
    unmapped (old ▸ (BicliqueTable.maps_of_live m yes).ren B.name_inj.injOn))
  let f (i : Fin 8) := B.name (Fin.ofNat 6 i.val)
  have atName (i : Fin 6) : f (Fin.castAdd 2 i)=B.name i := by simp [f]
  have printed := biclique_edges m
  apply print_copy (checked_copy checked) (f := f)
  · rw [printed,supp_ren]
    intro a ha b hb eq
    obtain ⟨i,_,rfl⟩ := mem_image.1 ha
    obtain ⟨j,_,rfl⟩ := mem_image.1 hb
    exact congrArg (Fin.castAdd 2) (B.name_inj ((atName i).symm.trans (eq.trans (atName j))))
  · rw [printed,ren_ren]
    exact (funext atName : f ∘ Fin.castAdd 2 = B.name).symm ▸ old.symm

end Seven.GateCore
