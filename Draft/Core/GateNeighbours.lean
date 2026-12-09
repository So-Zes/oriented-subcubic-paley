module

public import Draft.Core.GateStrategies
public import Draft.Core.GateMatches
public import Draft.Core.ShortGateRow

@[expose] public section

/-!
# The graph neighbours of the numbered boundary slots

Actual residual tips exist at every listed degree-two vertex of a cubic
host. A run or mark supplies its arm neighbour directly. These are the
vertices compared for adjacency by the short directed request table.
-/

namespace Seven.GateTable

open Finset

namespace Physical

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}
    {i : InducedClusters.Index F.graph} {P : Stencil} {φ : ℕ → ℕ} (H : Physical F P φ i)
    (o : Oriented G) (clean : NoGoodRun G K) (d : Subcubic G) (legal : Oriented F.graph)

local notation "C" => InducedClusters.cluster i
local notation "N" => P.names φ (contacts F o clean i φ)
local notation "T" => F.gateShape o clean C
local notation "D" => F.gateCut o clean C

structure Boundary (F : MoveFamily G K X) (o : Oriented G) (clean : NoGoodRun G K)
    (region : ArcPin.ArcSet) (outside inside : ℕ) : Prop where
  label : outside ∈ F.gateLabels o clean region
  member : inside ∈ F.gateCut o clean region
  near : Nb G inside outside

private theorem raw_boundary {z w : ℕ} (hz : z ∈ supp C) (hit : w ∈ F.tipsAt o clean C z) :
    Boundary F o clean C w z := by
  obtain ⟨s,present⟩ := (F.mem_tips o clean C (InducedClusters.subset i) hz).1 hit
  obtain ⟨near,off⟩ := mem_sdiff.1 hit
  exact ⟨mem_sdiff.2 ⟨mem_biUnion.2 ⟨.tip z w s,present,by simp [GatePiece.labels]⟩,off⟩,
    mem_union_left _ hz,mem_nbs.1 near⟩

include H d legal in
private theorem named_tip (girth : Girth5 G) (cubic : ∀ v ∈ supp G, deg G v=3)
    (sites : ∀ m ∈ F.moves, m.firstSite ∈ X ∧ m.lastSite ∈ X) {z : ℕ} (tip : z ∈ P.tips) :
    Boundary F o clean C (tipName F o clean i (φ z)) (φ z) := by
  obtain ⟨hz,thin⟩ := H.listed z tip
  have central : φ z ∈ supp C := by rw [H.copy,supp_ren]; exact mem_image_of_mem φ hz
  have host := (mem_sdiff.1 (F.support (supp_mono (InducedClusters.subset i) central))).1
  have count := F.exact_tips o clean d legal girth sites central
  have two := (H.degree hz).trans thin
  have full := cubic (φ z) host
  obtain ⟨w,hw⟩ := card_pos.1 (by omega : 0<(F.tipsAt o clean C (φ z)).card)
  rw [tipName_eq F o clean d legal (by omega : 2≤deg C (φ z)) hw]
  exact raw_boundary o clean central hw

private theorem move_boundary (sites : ∀ m ∈ F.moves, m.firstSite ∈ X ∧ m.lastSite ∈ X)
    {m : LegMove} (hm : m ∈ F.moves) (key : m.old ∈ C) :
    Boundary F o clean C m.firstSite m.first ∧ Boundary F o clean C m.lastSite m.last := by
  have inGate := F.piece_member o clean C hm key
  have val := F.valid m hm
  have build {v a : ℕ} (site : v ∈ X) (tree : v ∈ K) (arm : a ∈ m.arms) (listed : v ∈ (m.gate G).labels)
      (nb : Nb G a v) : Boundary F o clean C v a := by
    have core : v ∉ supp C := fun h => (mem_sdiff.1 (F.support (supp_mono (InducedClusters.subset i) h))).2 site
    have remote : v ∉ (F.clusterGate o clean C).privateSites := by
      intro bad
      obtain ⟨q,hq,b⟩ := mem_biUnion.1 bad
      obtain ⟨n,hn,_,rfl⟩ := F.piece_witness o clean C hq
      exact (mem_sdiff.1 (((F.valid n hn).gateContact o clean).inside b)).2 tree
    exact ⟨mem_sdiff.2 ⟨mem_biUnion.2 ⟨_,mem_union_left _ inGate,listed⟩,fun h => (mem_union.1 h).elim core remote⟩,
      mem_union_right _ (mem_biUnion.2 ⟨_,inGate,(m.inner_gate G).symm ▸ arm⟩),nb⟩
  have xy := sites m hm
  have first : m.first ∈ m.arms := mem_insert_self ..
  have last : m.last ∈ m.arms := mem_insert_of_mem (mem_singleton_self _)
  rcases val.shape with ⟨eq,same,inK,_,star⟩ | ⟨pair,_,_⟩
  · have done := build xy.1 inK first (by simp [LegMove.gate,eq,GatePiece.labels]) star.nb₁
    exact ⟨done,by simpa only [←eq,←same] using done⟩
  · have diff := o.ne pair.middle
    exact ⟨build xy.1 pair.leftIn first (by simp [LegMove.gate,diff,GatePiece.labels]) pair.left,
      build xy.2 pair.rightIn last (by simp [LegMove.gate,diff,GatePiece.labels]) pair.right⟩

include H d legal in
theorem port_boundary (girth : Girth5 G) (cubic : ∀ v ∈ supp G, deg G v=3)
    (sites : ∀ m ∈ F.moves, m.firstSite ∈ X ∧ m.lastSite ∈ X)
    (p : Port) (idx : p.slot < P.ports.length) :
    Boundary F o clean C (p.name N) (placement F φ (p.neighbour P)) := by
  let src := P.ports[p.slot]
  have listed : src ∈ P.ports := List.getElem_mem idx
  have read : P.ports.getD p.slot (.tip 0) = src := by
    simp [src,List.getD_eq_getElem?_getD,idx]
  cases tag : src with
  | tip z =>
    have occurs : Source.tip z ∈ P.ports := tag ▸ listed
    have t : z ∈ P.tips := by simpa [Stencil.ports] using occurs
    have h := H.named_tip o clean d legal girth cubic sites t
    have physical := read.trans tag
    cases p <;> simp only [Port.slot] at physical <;>
      simpa only [Port.name,Port.neighbour,Stencil.names,Port.slot,physical,contacts,placement] using h
  | moved e =>
    have occurs : Source.moved e ∈ P.ports := tag ▸ listed
    have used : e ∈ P.edges ∧ P.state e ≠ .direct := by simpa [Stencil.ports] using occurs
    cases found : F.atEdge (φ e.1,φ e.2) with
    | none => exact (used.2 ((H.kinds e used.1).trans (by simp [mode,found]))).elim
    | some m =>
      obtain ⟨hm,key⟩ := F.atEdge_some found
      have inC : m.old ∈ C := H.copy.symm ▸ key.symm ▸ map_mem_ren (List.mem_toFinset.2 used.1)
      obtain ⟨a,b⟩ := move_boundary o clean sites hm inC
      have physical := read.trans tag
      cases p with
      | first =>
        simp only [Port.slot] at physical
        simpa only [Port.name,Port.neighbour,Stencil.names,Port.slot,physical,contacts,placement,found,Bool.false_eq_true,ite_false] using a
      | last =>
        simp only [Port.slot] at physical
        simpa only [Port.name,Port.neighbour,Stencil.names,Port.slot,physical,contacts,placement,found,ite_true] using b

end Physical
end Seven.GateTable
