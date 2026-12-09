module

public import Draft.Core.GateDegree
public import Draft.Core.ClusterFibres
public import Draft.Core.MoveCatalog

@[expose] public section

/-!
# The exterior edge of every degree-two gate vertex

For an induced cluster every original neighbour in the cut pays for an
edge of the cluster. Direct edges have one such neighbour, and the two
endpoints of a synthetic edge specify a single physical move. Thus the
upper bound on raw ports is exact.
-/

namespace Seven.MoveFamily

open Finset

variable {G C : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}

private theorem matched_neighbour {m : LegMove} {z a : ℕ} (hm : m ∈ F.moves) (key : m.old ∈ C)
    (sites : m.firstSite ∈ X ∧ m.lastSite ∈ X) (outside : z ∉ X) (arm : a ∈ m.arms)
    (near : Nb G z a) : ∃ t, Nb C z t ∧ F.Origin z t a := by
  have h := F.valid m hm
  have left (l : z=m.left) (p : a=m.first) : ∃ t, Nb C z t ∧ F.Origin z t a :=
    ⟨_,l.symm ▸ Nb.of_mem' key,Or.inr ⟨m,hm,Or.inl ⟨l,rfl,p⟩⟩⟩
  have right (r : z=m.right) (p : a=m.last) : ∃ t, Nb C z t ∧ F.Origin z t a :=
    ⟨_,r.symm ▸ Nb.of_mem key,Or.inr ⟨m,hm,Or.inr ⟨r,rfl,p⟩⟩⟩
  have fs : z≠m.firstSite := fun e => outside (e.symm ▸ sites.1)
  have ls : z≠m.lastSite := fun e => outside (e.symm ▸ sites.2)
  rcases h.shape with ⟨single,_,_,_,star⟩ | ⟨_,first,last⟩
  · have aa : a=m.first := by simpa [LegMove.arms,←single] using arm
    rcases (star.nb _).1 (aa ▸ near.symm) with illegal | l | r
    exacts [(fs illegal).elim,left l aa,right r (aa.trans single)]
  · rcases mem_insert.1 arm with p | e
    · rcases (first.nb _).1 (p ▸ near.symm) with illegal | middle | l
      exacts [(fs illegal).elim,(outside (middle.symm ▸ h.lastIn)).elim,left l p]
    · have p := mem_singleton.1 e
      rcases (last.nb _).1 (p ▸ near.symm) with illegal | middle | r
      exacts [(ls illegal).elim,(outside (middle.symm ▸ h.firstIn)).elim,right r p]

private theorem unique_receipt (girth : Girth5 G) (legal : Oriented F.graph) (sub : C ⊆ F.graph)
    (unique : ∀ m ∈ F.moves, ∀ n ∈ F.moves, m.old ∈ C → m.old=n.old → m=n)
    {z t a b : ℕ} (near : Nb C z t) (pa : F.Origin z t a) (pb : F.Origin z t b) : a=b := by
  let M (m : LegMove) (u : ℕ) :=
    (z=m.left ∧ t=m.right ∧ u=m.first) ∨ (z=m.right ∧ t=m.left ∧ u=m.last)
  have original {u : ℕ} {m : LegMove} (hm : m ∈ F.moves) (h : M m u) : ¬Nb G z t := by
    rcases h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
    exacts [(F.valid m hm).remote girth,fun old => (F.valid m hm).remote girth old.symm]
  have key {m : LegMove} {u : ℕ} (hm : m ∈ F.moves) (moved : M m u) :
      m.old ∈ C ∧ (m.old=(z,t) ∨ m.old=(t,z)) := by
    have old : m.old ∈ F.graph := mem_union_right _ (mem_image_of_mem LegMove.old hm)
    rcases moved with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
    · exact ⟨near.resolve_left (fun wrong => legal _ _ (sub wrong) old),Or.inr rfl⟩
    · exact ⟨near.resolve_right (fun wrong => legal _ _ (sub wrong) old),Or.inl rfl⟩
  rcases pa with ⟨atA,_,arc⟩ | ⟨m,hm,ia⟩ <;> rcases pb with ⟨atB,_,arc'⟩ | ⟨n,hn,ib⟩
  · exact atA.trans atB.symm
  · exact (original hn ib arc).elim
  · exact (original hm ia arc').elim
  · obtain ⟨km,em⟩ := key hm ia
    obtain ⟨kn,en⟩ := key hn ib
    have anti := (legal.mono sub) z t
    have eq : m.old=n.old := by grind
    obtain rfl := unique m hm n hn km eq
    have ne := m.apart
    rcases ia with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rcases ib with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> grind

variable (F) (o : Oriented G) (clean : NoGoodRun G K)

theorem exact_tips {i : InducedClusters.Index F.graph} (d : Subcubic G) (legal : Oriented F.graph)
    (girth : Girth5 G) (sites : ∀ m ∈ F.moves, m.firstSite ∈ X ∧ m.lastSite ∈ X)
    {z : ℕ} (hz : z ∈ supp (InducedClusters.cluster i)) :
    (F.tipsAt o clean (InducedClusters.cluster i) z).card + deg (InducedClusters.cluster i) z = deg G z := by
  classical
  let C := InducedClusters.cluster i
  let A := nbs G z ∩ F.gateCut o clean C
  have sub : C ⊆ F.graph := InducedClusters.subset i
  have out {a : ℕ} (h : a ∈ supp C) : a ∉ X := (mem_sdiff.1 (F.support (supp_mono sub h))).2
  have old {u v : ℕ} (hu : u ∈ supp C) (hv : v ∈ supp C) (edge : (u,v) ∈ G) : (u,v) ∈ C :=
    mem_inside.2 ⟨mem_union_left _ (mem_del.2 ⟨edge,out hu,out hv⟩),
      InducedClusters.support i ▸ hu,InducedClusters.support i ▸ hv⟩
  have found (a : ℕ) (ha : a ∈ A) : ∃ t ∈ nbs C z, F.Origin z t a := by
    obtain ⟨hit,loc⟩ := mem_inter.1 ha
    have nb := mem_nbs.1 hit
    rcases mem_union.1 loc with hc | priv
    · exact ⟨a,mem_nbs.2 (nb.imp (old hz hc) (old hc hz)),Or.inl ⟨rfl,out hc,nb⟩⟩
    · obtain ⟨p,hp,inside⟩ := mem_biUnion.1 priv
      obtain ⟨m,hm,key,rfl⟩ := F.piece_witness o clean C hp
      obtain ⟨t,zt,receipt⟩ := matched_neighbour hm key (sites m hm) (out hz) ((m.inner_gate G) ▸ inside) nb
      exact ⟨t,mem_nbs.2 zt,receipt⟩
  choose receipt mem paid using found
  let assign (a : ℕ) := if h : a ∈ A then receipt a h else 0
  have use {a : ℕ} (ha : a ∈ A) : assign a=receipt a ha := dite_eq_left ha
  have inverse : A.card ≤ (nbs C z).card := by
    apply card_le_card_of_injOn assign
    · intro a ha
      change assign a ∈ nbs C z
      rw [use ha]
      exact mem a ha
    · intro a ha b hb eq
      change assign a=assign b at eq
      rw [use ha,use hb] at eq
      exact unique_receipt girth legal sub (fun m hm n hn key same => F.unique_cluster_move hm hn same o d legal key)
        (mem_nbs.1 (mem a ha)) (paid a ha) (eq.symm ▸ paid b hb)
  apply le_antisymm (F.tip_bound o clean C sub legal z)
  have sum := card_sdiff_add_card_inter (nbs G z) (F.gateCut o clean C)
  rw [deg_eq_card_nbs (legal.mono sub),deg_eq_card_nbs o]
  change (nbs G z).card ≤ (nbs G z \ F.gateCut o clean C).card + (nbs C z).card
  exact sum.symm.le.trans (Nat.add_le_add_left inverse _)

end Seven.MoveFamily
