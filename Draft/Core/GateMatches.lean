module

public import Draft.Core.GateActualNames

@[expose] public section

/-!
# Matching every actual gate piece to its numbered rule

The direct and signed-tip cases use the induced cluster on the surviving
vertices. A marked or paired piece instead supplies a physical move above
its edge. The choice of a representative in this fibre therefore keeps
both actual arm names and signs.
-/

namespace Seven.GateTable.Physical

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}
    {i : InducedClusters.Index F.graph} {P : Stencil} {φ : ℕ → ℕ} (H : Physical F P φ i)
    (o : Oriented G) (clean : NoGoodRun G K) (d : Subcubic G) (legal : Oriented F.graph)

local notation "C" => InducedClusters.cluster i
local notation "N" => P.names φ (contacts F o clean i φ)
local notation "T" => F.gateShape o clean C

include H in
private theorem at_name {z : ℕ} (hz : z ∈ supp P.edges.toFinset) : (N).index (φ z)=z :=
  P.inverse_at φ H.injective hz

include H in
private theorem direct_rule (girth : Girth5 G) {x y : ℕ} (present : GatePiece.direct x y ∈ (T).pieces) :
    ∃ r ∈ P.rules, Matches (T).core N (.direct x y) r := by
  obtain ⟨orig,hx,hy⟩ := F.direct_internal o clean C present
  have sub := InducedClusters.subset i
  have away {a : ℕ} (h : a ∈ supp C) := (mem_sdiff.1 (F.support (supp_mono sub h))).2
  have member : (x,y) ∈ C := mem_inside.2 ⟨mem_union_left _ (mem_del.2 ⟨orig,away hx,away hy⟩),
    InducedClusters.support i ▸ hx,InducedClusters.support i ▸ hy⟩
  obtain ⟨e,he,names⟩ := H.edge_names member
  obtain ⟨xeq,yeq⟩ := Prod.mk.inj names
  subst x
  subst y
  have none := original_key (F := F) girth orig
  have state : P.state e=.direct := (H.kinds e he).trans (by simp [mode,none])
  have real : Matches (T).core N (.direct (φ e.1) (φ e.2)) (.direct ((N).index (φ e.1)) ((N).index (φ e.2))) :=
    .direct _ _ hx hy
  have used := List.mem_toFinset.2 he
  exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem (f:=P.edgeRule) he),
    by simpa only [Stencil.edgeRule,state,H.at_name o clean (fst_mem_supp used),
      H.at_name o clean (snd_mem_supp used)] using real⟩

include H d legal in
private theorem tip_rule {z w : ℕ} {s : Bool} (present : GatePiece.tip z w s ∈ (T).pieces) :
    ∃ r ∈ P.rules, Matches (T).core N (.tip z w s) r := by
  have sub := InducedClusters.subset i
  obtain ⟨core,outer,wire⟩ := (F.tip_iff o clean C sub).1 present
  obtain ⟨x,hx,rfl⟩ := H.member_name core
  have receipt := (F.mem_tips o clean C sub core).2 ⟨s,present⟩
  have upper := F.tip_bound o clean C sub legal (φ x)
  have atLeast := card_pos.2 (show (F.tipsAt o clean C (φ x)).Nonempty from ⟨w,receipt⟩)
  have capacity := d (φ x)
  have same := H.degree hx
  have lower := H.minimum x hx
  have size : deg C (φ x)=2 := by omega
  have listed := H.tips x hx (same ▸ size)
  have wEq := tipName_eq F o clean d legal (by omega : 2≤deg C (φ x)) receipt
  obtain ⟨a,_,t⟩ := P.named_slot φ (contacts F o clean i φ) (P.tip_port listed)
  change (N).first (P.addr (.tip x)) = tipName F o clean i (φ x) at a
  change (N).toward (P.addr (.tip x)) = dir G (φ x) (tipName F o clean i (φ x)) at t
  rw [wEq] at a t
  have off : (N).first (P.addr (.tip x)) ∉ (T).core := by
    rw [a]
    exact fun h => outer (mem_union_left _ h)
  have real : Matches (T).core N _ _ := Matches.tip (φ x) (P.addr (.tip x)) core off
  refine ⟨P.tipRule x,List.mem_append_left _ (List.mem_map_of_mem (f:=P.tipRule) listed),?_⟩
  simpa only [Stencil.tipRule,a,t,← wire.eq_dir o,H.at_name o clean hx] using real

include H d legal in
private theorem moved_rule (sites : ∀ m ∈ F.moves, m.firstSite ∈ X ∧ m.lastSite ∈ X)
    {m : LegMove} (hm : m ∈ F.moves) (key : m.old ∈ C) :
    ∃ r ∈ P.rules, Matches (T).core N (m.gate G) r := by
  obtain ⟨e,he,map⟩ := H.edge_names key
  have on : F.atEdge (φ e.1,φ e.2)=some m := map.symm ▸ chosen_move F o d legal hm key
  have reverse := Prod.mk.inj map
  change φ e.1=m.right ∧ φ e.2=m.left at reverse
  have original := H.core_mem he
  have cL : m.left ∈ (T).core := reverse.2 ▸ original.2
  have cR : m.right ∈ (T).core := reverse.1 ▸ original.1
  have off {v : ℕ} (cut : v ∈ X) : v ∉ (T).core := fun h =>
    (mem_sdiff.1 (F.support (supp_mono (InducedClusters.subset i) h))).2 cut
  have st := H.kinds e he
  have used : P.state e ≠ .direct := by
    by_cases plain : m.first=m.last <;> simp [st,mode,on,plain]
  have ports := P.named_slot φ (contacts F o clean i φ) (P.moved_port he used)
  simp only [contacts,on] at ports
  obtain ⟨one,two,sign⟩ := ports
  have mem := List.mem_toFinset.2 he
  have ix : (N).index m.right=e.1 := reverse.1 ▸ H.at_name o clean (fst_mem_supp mem)
  have iy : (N).index m.left=e.2 := reverse.2 ▸ H.at_name o clean (snd_mem_supp mem)
  have site := sites m hm
  have out₁ : (N).first (P.addr (.moved e)) ∉ (T).core := one.symm ▸ off site.1
  have out₂ : (N).last (P.addr (.moved e)) ∉ (T).core := two.symm ▸ off site.2
  refine ⟨P.edgeRule e,List.mem_append_right _ (List.mem_map_of_mem (f:=P.edgeRule) he),?_⟩
  by_cases plain : m.first=m.last
  · have state : P.state e=.mark := st.trans (by simp [mode,on,plain])
    have real : Matches (T).core N _ _ := Matches.mark m.left m.first m.right (P.addr (.moved e)) cL cR out₁
    simpa only [Stencil.edgeRule,state,LegMove.gate,ite_eq_left plain,one,sign,ix,iy] using real
  · have state : P.state e=.run := st.trans (by simp [mode,on,plain])
    have real : Matches (T).core N _ _ := Matches.run m.left m.first m.last m.right (P.addr (.moved e)) cL cR out₁ out₂
    simpa only [Stencil.edgeRule,state,LegMove.gate,ite_eq_right plain,one,two,ix,iy] using real

include H d legal in
theorem match_rules (girth : Girth5 G) (sites : ∀ m ∈ F.moves, m.firstSite ∈ X ∧ m.lastSite ∈ X) :
    ∀ p ∈ (T).pieces, ∃ r ∈ P.rules, Matches (T).core N p r := by
  intro p hp
  have complex (nonempty : p.inner.Nonempty) : ∃ r ∈ P.rules, Matches (T).core N p r := by
    rcases mem_union.1 hp with chosen | raw
    · obtain ⟨m,hm,key,rfl⟩ := F.piece_witness o clean C chosen
      exact H.moved_rule o clean d legal sites hm key
    · obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.1 raw
      by_cases ha : a ∈ supp C <;> by_cases hb : b ∈ supp C <;>
        simp [GateArms.boundaryPiece,ha,hb,GatePiece.inner] at nonempty
  cases p with
  | direct x y => exact H.direct_rule o clean girth hp
  | tip z w s => exact H.tip_rule o clean d legal hp
  | mark => exact complex (by simp [GatePiece.inner])
  | run => exact complex (by simp [GatePiece.inner])

end Seven.GateTable.Physical
