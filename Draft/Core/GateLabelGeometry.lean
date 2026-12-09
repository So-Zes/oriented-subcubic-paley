module

public import Draft.Core.GateRowBank

@[expose] public section

/-!
# Distinct exterior names from paths inside the numbered gate

A path of one or two inside edges between distinct neighbours prevents
the two exterior contacts from being the same vertex. These are exactly
the local inequalities needed by the general request tables.
-/

namespace Seven.GateTable

open Finset

namespace Physical

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}
    {i : InducedClusters.Index F.graph} {P : Stencil} {φ : ℕ → ℕ} (H : Physical F P φ i)
    (o : Oriented G) (clean : NoGoodRun G K)

local notation "C" => InducedClusters.cluster i
local notation "placed" => placement F φ
local notation "D" => F.gateCut o clean C
local notation "L" => F.gateLabels o clean C
local notation "N" => P.names φ (contacts F o clean i φ)
local notation "S" => skeleton P.edges.toFinset P.state

include H in
/-- Every vertex supporting a numbered inside edge is physically deleted
when the cluster is patched. -/
theorem vertex_inside {z : Vertex ℕ} (inside : z ∈ supp S) : placed z ∈ D := by
  rw [H.skeleton_eq] at inside
  cases z with
  | inl v =>
    have core := centre_support inside
    have mem : φ v ∈ supp C := by
      rw [H.copy,supp_ren]
      exact mem_image_of_mem φ core
    exact mem_union_left _ mem
  | inr arc =>
    obtain ⟨e,s⟩ := arc
    obtain ⟨he,moved,_⟩ := arm_support inside
    cases found : F.atEdge (φ e.1,φ e.2) with
    | none => exact (moved (by simp [mode,found])).elim
    | some m =>
      obtain ⟨hm,old⟩ := F.atEdge_some found
      have key : m.old ∈ C := H.copy.symm ▸ old.symm ▸ map_mem_ren he
      apply mem_union_right
      apply mem_biUnion.2
      refine ⟨m.gate G,F.piece_member o clean C hm key,?_⟩
      rw [m.inner_gate]
      cases s <;> simp [placement,found,LegMove.arms]

include H in
theorem near_place {u v : Vertex ℕ} (near : Nb S u v) : Nb G (placed u) (placed v) := by
  have sub : ren φ P.edges.toFinset ⊆ F.graph := H.copy ▸ InducedClusters.subset i
  rw [H.skeleton_eq] at near
  exact near.imp (placed_edges F φ sub _) (placed_edges F φ sub _)

include H in
theorem distinct_names (girth : Girth5 G) (d : Subcubic G) (legal : Oriented F.graph)
    (cubic : ∀ v ∈ supp G, deg G v=3) (sites : ∀ m ∈ F.moves, m.firstSite ∈ X ∧ m.lastSite ∈ X)
    {a b : Port} (ha : a.slot < P.ports.length) (hb : b.slot < P.ports.length)
    (close : WithinTwo S (a.neighbour P) (b.neighbour P)) : a.name N≠b.name N := by
  obtain ⟨ao,_,ua⟩ := H.port_boundary o clean d legal girth cubic sites a ha
  obtain ⟨_,_,vb⟩ := H.port_boundary o clean d legal girth cubic sites b hb
  intro same
  rw [← same] at vb
  cases close with
  | edge near => exact girth.three _ _ _ (H.near_place near) vb ua
  | two ne z first last =>
    have sub : ren φ P.edges.toFinset ⊆ F.graph := H.copy ▸ InducedClusters.subset i
    have inj := placement_inj F φ sub H.injective
    rw [← H.skeleton_eq] at inj
    have inside : placed z ∈ D := H.vertex_inside o clean first.right_mem
    have distinct : placed z ≠ a.name N := fun eq => (mem_sdiff.1 ao).2 (eq ▸ inside)
    exact girth.four _ _ _ _ (fun eq => ne (inj first.left_mem last.right_mem eq)) distinct
      (H.near_place first) (H.near_place last) vb ua.symm

end Physical
end Seven.GateTable
