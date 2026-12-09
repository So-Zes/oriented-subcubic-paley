module

public import Draft.Core.GatePorts

@[expose] public section

/-!
# Enumerating the three kinds of internal cluster arcs

An original arc of an induced cluster appears as a direct gate edge.
Every other arc is the unique shore key of a mark or a run once the
cluster-fibre theorem is applied. The raw exterior arcs of the gate are
exactly the remaining neighbours outside the cluster and its private arms.
-/

namespace Seven.MoveFamily

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X) (o : Oriented G) (clean : NoGoodRun G K)
    (C : ArcPin.ArcSet)

local notation "B" => F.clusterGate o clean C
local notation "T" => F.gateShape o clean C

theorem private_subset : (B).privateSites ⊆ X := by
  intro a ha
  obtain ⟨p,hp,inP⟩ := mem_biUnion.1 ha
  obtain ⟨m,hm,_,rfl⟩ := F.piece_witness o clean C hp
  exact (F.valid m hm).removed ((m.inner_gate G) ▸ inP)

theorem disjoint_private (sub : C ⊆ F.graph) : Disjoint (supp C) (B).privateSites := by
  apply disjoint_left.2
  exact fun _ hz arm => (mem_sdiff.1 (F.support (supp_mono sub hz))).2 (F.private_subset o clean C arm)

theorem internal_direct (sub : C ⊆ F.graph) {x y : ℕ} (edge : (x,y) ∈ G)
    (xIn : x ∈ supp C) (yIn : y ∈ supp C) : GatePiece.direct x y ∈ (T).pieces := by
  have privateOff := disjoint_left.1 (F.disjoint_private o clean C sub)
  have raw : (x,y) ∈ (B).raw (supp C) := mem_filter.2 ⟨mem_del.2 ⟨edge,privateOff xIn,privateOff yIn⟩,Or.inl xIn⟩
  have eq : GateArms.boundaryPiece (supp C) (x,y) = .direct x y := by simp [GateArms.boundaryPiece,xIn,yIn]
  exact mem_union_right _ (eq ▸ mem_image_of_mem _ raw)

theorem direct_internal {x y : ℕ} (present : GatePiece.direct x y ∈ (T).pieces) :
    (x,y) ∈ G ∧ x ∈ supp C ∧ y ∈ supp C := by
  rcases mem_union.1 present with mark | reg
  · obtain ⟨m,_,_,eq⟩ := F.piece_witness o clean C mark
    by_cases h : m.first=m.last <;> simp [LegMove.gate,h] at eq
  · obtain ⟨⟨a,b⟩,raw,eq⟩ := mem_image.1 reg
    have original : (a,b) ∈ G := del_subset (mem_filter.1 raw).1
    by_cases left : a ∈ supp C <;> by_cases right : b ∈ supp C <;>
      simp [GateArms.boundaryPiece,left,right] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨original,left,right⟩

theorem classify_edge (sub : C ⊆ F.graph) (girth : Girth5 G) {x y : ℕ} (edge : (x,y) ∈ C) :
    ((x,y) ∈ G ∧ GatePiece.direct x y ∈ (T).pieces) ∨
      ((x,y) ∉ G ∧ ∃ m ∈ F.moves, m.old = (x,y) ∧ m.gate G ∈ (T).pieces) := by
  rcases mem_union.1 (sub edge) with old | inserted
  · have orig := del_subset old
    exact Or.inl ⟨orig,F.internal_direct o clean C sub orig (fst_mem_supp edge) (snd_mem_supp edge)⟩
  · obtain ⟨m,hm,eq⟩ := mem_image.1 inserted
    have key := eq.symm ▸ edge
    refine Or.inr ⟨?_,m,hm,eq,mem_union_left _ (F.piece_member o clean C hm key)⟩
    intro original
    have old : m.old ∈ G := by rw [eq]; exact original
    exact (F.valid m hm).remote girth (Or.inr old)

/-- A `tip` piece is exactly an original boundary edge at a core vertex
whose other endpoint is outside all private arms of the cluster. -/
theorem tip_iff (sub : C ⊆ F.graph) {z w : ℕ} {s : Bool} :
    GatePiece.tip z w s ∈ (T).pieces ↔ z ∈ supp C ∧ w ∉ F.gateCut o clean C ∧ SArc G s z w := by
  constructor
  · intro present
    rcases mem_union.1 present with arm | reg
    · obtain ⟨m,_,_,eq⟩ := F.piece_witness o clean C arm
      by_cases h : m.first=m.last <;> simp [LegMove.gate,h] at eq
    · obtain ⟨⟨a,b⟩,raw,eq⟩ := mem_image.1 reg
      obtain ⟨surv,ab⟩ := mem_filter.1 raw
      obtain ⟨original,aClean,bClean⟩ := mem_del.1 surv
      by_cases left : a ∈ supp C <;> by_cases right : b ∈ supp C <;>
        simp [GateArms.boundaryPiece,left,right] at eq
      · obtain ⟨rfl,rfl,rfl⟩ := eq
        exact ⟨left,fun h => (mem_union.1 h).elim right bClean,sarc_true.2 original⟩
      · obtain ⟨rfl,rfl,rfl⟩ := eq
        exact ⟨right,fun h => (mem_union.1 h).elim left aClean,sarc_false.2 original⟩
      · exact (ab.elim left right).elim
  · rintro ⟨core,away,edge⟩
    have noCore : w ∉ supp C := fun h => away (mem_union_left _ h)
    have noArm : w ∉ (B).privateSites := fun h => away (mem_union_right _ h)
    have zClean := disjoint_left.1 (F.disjoint_private o clean C sub) core
    cases s with
    | true =>
      have raw : (z,w) ∈ (B).raw (supp C) := mem_filter.2 ⟨mem_del.2 ⟨sarc_true.1 edge,zClean,noArm⟩,Or.inl core⟩
      have eq : GateArms.boundaryPiece (supp C) (z,w) = .tip z w true := by simp [GateArms.boundaryPiece,core,noCore]
      exact mem_union_right _ (eq ▸ mem_image_of_mem _ raw)
    | false =>
      have raw : (w,z) ∈ (B).raw (supp C) := mem_filter.2 ⟨mem_del.2 ⟨sarc_false.1 edge,noArm,zClean⟩,Or.inr core⟩
      have eq : GateArms.boundaryPiece (supp C) (w,z) = .tip z w false := by simp [GateArms.boundaryPiece,noCore]
      exact mem_union_right _ (eq ▸ mem_image_of_mem _ raw)

end Seven.MoveFamily
