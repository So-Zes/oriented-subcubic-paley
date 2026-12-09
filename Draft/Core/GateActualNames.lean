module

public import Draft.Core.GateArmIndex
public import Draft.Core.GateStencil
public import Draft.Core.GateTipCount

@[expose] public section

/-!
# The physical boundary names in a numbered gate stencil

A signed tip records its unique remaining neighbour. A marked edge records
the arm or arms above its actual shore key. The member of an induced
cluster with that key is unique, including when another part of the
reduction has parallel marks.
-/

namespace Seven.GateTable

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X) (o : Oriented G)
    (clean : NoGoodRun G K) {i : InducedClusters.Index F.graph}

local notation "C" => InducedClusters.cluster i

set_option backward.proofsInPublic true in
noncomputable def tipName (i : InducedClusters.Index F.graph) (z : ℕ) := by
  classical
  exact if h : (F.tipsAt o clean (InducedClusters.cluster i) z).Nonempty then h.choose else 0

theorem tipName_eq (d : Subcubic G) (legal : Oriented F.graph) {z w : ℕ} (thin : 2≤deg C z)
    (physical : w ∈ F.tipsAt o clean C z) : tipName F o clean i z=w := by
  have has : (F.tipsAt o clean C z).Nonempty := ⟨w,physical⟩
  exact (show tipName F o clean i z=has.choose by simp only [tipName,dite_eq_left has]).trans
    (F.unique_tip o clean C (InducedClusters.subset i) legal d thin has.choose_spec physical)

include o in
theorem chosen_move (d : Subcubic G) (legal : Oriented F.graph) {m : LegMove}
    (hm : m ∈ F.moves) (key : m.old ∈ C) : F.atEdge m.old=some m := by
  let live : ∃ p ∈ F.moves, p.old=m.old := ⟨m,hm,rfl⟩
  simp only [MoveFamily.atEdge,dite_eq_left live]
  exact congrArg some (F.unique_cluster_move live.choose_spec.1 hm live.choose_spec.2 o d legal
    (live.choose_spec.2.symm ▸ key))

noncomputable def contacts (i : InducedClusters.Index F.graph) (φ : ℕ → ℕ) : Source → Stencil.Contact
  | .tip z => let w := tipName F o clean i (φ z); ⟨w,w,dir G (φ z) w⟩
  | .moved e =>
    match F.atEdge (φ e.1,φ e.2) with
    | none => ⟨0,0,false⟩
    | some m => ⟨m.firstSite,m.lastSite,dir G m.first m.firstSite⟩

structure Physical (P : Stencil) (φ : ℕ → ℕ) (i : InducedClusters.Index F.graph) : Prop where
  copy : InducedClusters.cluster i=ren φ P.edges.toFinset
  injective : Set.InjOn φ ↑(supp P.edges.toFinset)
  kinds : ∀ e ∈ P.edges, P.state e=mode F φ e
  minimum : ∀ z ∈ supp P.edges.toFinset, 2≤deg P.edges.toFinset z
  tips : ∀ z ∈ supp P.edges.toFinset, deg P.edges.toFinset z=2 → z ∈ P.tips
  listed : ∀ z ∈ P.tips, z ∈ supp P.edges.toFinset ∧ deg P.edges.toFinset z=2

namespace Physical

variable {F} {P : Stencil} {φ : ℕ → ℕ} (H : Physical F P φ i)

include H in
theorem core_mem {e : ℕ × ℕ} (he : e ∈ P.edges) :
    φ e.1 ∈ supp C ∧ φ e.2 ∈ supp C := by
  have mapped : (φ e.1,φ e.2) ∈ C := H.copy.symm ▸ map_mem_ren (List.mem_toFinset.2 he)
  exact ⟨fst_mem_supp mapped,snd_mem_supp mapped⟩

include H in
theorem member_name {w : ℕ} (hw : w ∈ supp C) : ∃ z ∈ supp P.edges.toFinset, φ z=w := by
  rw [H.copy,supp_ren] at hw
  exact mem_image.1 hw

include H in
theorem edge_names {w v : ℕ} (hw : (w,v) ∈ C) : ∃ e ∈ P.edges, (φ e.1,φ e.2)=(w,v) := by
  rw [H.copy] at hw
  obtain ⟨e,he,equal⟩ := mem_ren.1 hw
  exact ⟨e,List.mem_toFinset.1 he,equal⟩

include H in
theorem degree {z : ℕ} (hz : z ∈ supp P.edges.toFinset) : deg C (φ z)=deg P.edges.toFinset z := by
  rw [H.copy,deg_ren H.injective hz]

theorem original_key (girth : Girth5 G) {x y : ℕ} (arc : (x,y) ∈ G) :
    F.atEdge (x,y)=none := by
  cases found : F.atEdge (x,y) with
  | none => rfl
  | some m =>
    obtain ⟨hm,key⟩ := F.atEdge_some found
    have old : m.old ∈ G := key.symm ▸ arc
    exact ((F.valid m hm).remote girth (Nb.of_mem' old)).elim

end Physical
end Seven.GateTable
