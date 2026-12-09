module

public import Draft.Core.CapGateMoves
public import Draft.Core.GateDegree
public import Draft.Core.GateRows

@[expose] public section

/-! # Restoring a cluster from its labelled internal arcs and residual tips

The numerical colours name the arm sites. Every actual direct or
replaced internal arc then has one labelled relation. An exterior
contact at a vertex of degree at least two has a unique physical sign.
-/

namespace Seven.MoveFamily

open Finset EndGate InducedClusters

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X)
    (o : Oriented G) (clean : NoGoodRun G K) (i : Index F.graph)
local notation "C" => cluster i
local notation "T" => F.gateShape o clean C

theorem original_in_cluster {a b : ℕ} (edge : (a,b) ∈ G) (ha : a ∈ supp C) (hb : b ∈ supp C) : (a,b) ∈ C := by
  have live {v : ℕ} (h : v ∈ supp C) : v ∉ X := (mem_sdiff.1 (F.support (supp_mono (subset i) h))).2
  have old : (a,b) ∈ F.graph := mem_union_left _ (mem_del.2 ⟨edge,live ha,live hb⟩)
  exact mem_inside.2 ⟨old,InducedClusters.support i ▸ ha,InducedClusters.support i ▸ hb⟩

theorem tip_choice (legal : Oriented F.graph) (d : Subcubic G) (z : ℕ) (f : ℕ → Label)
    (degree : 2≤deg C z) : ∃ s w, ∀ y t, GatePiece.tip z y t ∈ (T).pieces → t=s ∧ f y=w := by
  classical
  by_cases has : ∃ (y : ℕ) (t : Bool), GatePiece.tip z y t ∈ (T).pieces
  · obtain ⟨v,r,hr⟩ := has
    obtain ⟨here,_,near⟩ := (F.tip_iff o clean C (subset i)).1 hr
    refine ⟨r,f v,?_⟩
    intro y t h
    have first := (F.mem_tips o clean C (subset i) here).2 ⟨t,h⟩
    have other := (F.mem_tips o clean C (subset i) here).2 ⟨r,hr⟩
    have eq := F.unique_tip o clean C (subset i) legal d degree first other
    subst y
    exact ⟨((F.tip_iff o clean C (subset i)).1 h).2.2.unique o near,rfl⟩
  · exact ⟨false,0,fun y t h => False.elim (has ⟨y,t,h⟩)⟩

theorem tip_degree (legal : Oriented F.graph) (d : Subcubic G) {z w : ℕ} {s : Bool}
    (hit : GatePiece.tip z w s ∈ (T).pieces) : deg C z≤2 := by
  obtain ⟨here,_,_⟩ := (F.tip_iff o clean C (subset i)).1 hit
  have atTip := (F.mem_tips o clean C (subset i) here).2 ⟨s,hit⟩
  have positive := card_pos.2 (show (F.tipsAt o clean C z).Nonempty from ⟨w,atTip⟩)
  have bound := F.tip_bound o clean C (subset i) legal z
  have cubic := d z
  omega

theorem row_of_edges (legal : Oriented F.graph) (d : Subcubic G) (girth : Girth5 G) (live : (supp C).Nonempty)
    (restore : ∀ f : ℕ → Label, ∃ c : ℕ → Label, (∀ v ∉ supp C, c v=f v) ∧
      (∀ e ∈ C, (F.piece e).Fits c) ∧ ∀ z w s, GatePiece.tip z w s ∈ (T).pieces → incident s (c z) (c w)) :
    F.GateRow o clean C := by
  apply GateRow.full _ _ _ _ (live.mono subset_union_left)
  intro f _ _
  obtain ⟨c,fix,internal,tip⟩ := restore f
  have shared : (T).shared f c=c := by
    funext v
    by_cases hv : v ∈ supp C
    · exact ite_eq_left hv
    · exact (ite_eq_right hv).trans (fix v hv).symm
  refine ⟨c,?_⟩
  rw [shared]
  intro p hp
  rcases mem_union.1 hp with arm | raw
  · obtain ⟨m,hm,old,rfl⟩ := F.piece_witness o clean C arm
    exact F.piece_move hm o d legal old ▸ internal m.old old
  · obtain ⟨⟨a,b⟩,present,rfl⟩ := mem_image.1 raw
    have edge : (a,b) ∈ G := del_subset (mem_filter.1 present).1
    by_cases ha : a ∈ supp C
    · by_cases hb : b ∈ supp C
      · have used := internal (a,b) (F.original_in_cluster i edge ha hb)
        rw [F.piece_direct girth edge] at used
        simpa only [GateArms.boundaryPiece,ha,hb,ite_true] using used
      · have bnd : GateArms.boundaryPiece (supp C) (a,b)=.tip a b true := by simp [GateArms.boundaryPiece,ha,hb]
        rw [bnd] at hp ⊢
        exact tip a b true hp
    · have bnd : GateArms.boundaryPiece (supp C) (a,b)=.tip b a false := by simp [GateArms.boundaryPiece,ha]
      rw [bnd] at hp ⊢
      exact tip b a false hp

end Seven.MoveFamily
