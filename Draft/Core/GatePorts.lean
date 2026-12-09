module

public import Draft.Core.MoveGate
public import Draft.Core.GateRenaming

@[expose] public section

/-!
# The physical boundary labels and short request paths of a cluster gate

Every label seen outside the cut is adjacent to the cut in the original
graph. For a marked or paired move its neighbour is a private arm. For
a signed boundary edge its neighbour is a retained cluster vertex. One
or two adjacent interior neighbours give the adjacency exclusions used
by the numbered gate requests.
-/

namespace Seven
open Finset

namespace LegMove

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {m : LegMove}

theorem Valid.arm_mem (move : m.Valid G K X) {a : ℕ} (ha : a ∈ m.arms) : a ∈ supp G := by
  rcases mem_insert.1 ha with eq | last
  exacts [eq.symm ▸ snd_mem_supp move.incoming,(mem_singleton.1 last).symm ▸ fst_mem_supp move.outgoing]

theorem Valid.label_incidence (move : m.Valid G K X) (o : Oriented G) {w : ℕ}
    (label : w ∈ (m.gate G).labels) : ∃ a ∈ m.arms, Nb G w a := by
  have first : m.first ∈ m.arms := mem_insert_self ..
  have last : m.last ∈ m.arms := mem_insert_of_mem (mem_singleton_self _)
  rcases move.shape with ⟨eq,_,_,_,star⟩ | ⟨run,_,_⟩
  · simp only [gate,ite_eq_left eq,GatePiece.labels,mem_insert,mem_singleton] at label
    rcases label with wl | wr | ws
    · exact ⟨_,first,wl.symm ▸ Nb.of_mem move.incoming⟩
    · exact ⟨_,last,wr.symm ▸ Nb.of_mem' move.outgoing⟩
    · exact ⟨_,first,ws.symm ▸ star.nb₁.symm⟩
  · simp only [gate,ite_eq_right (o.ne run.middle),GatePiece.labels,mem_insert,mem_singleton] at label
    rcases label with wl | wr | ws | ws
    · exact ⟨_,first,wl.symm ▸ Nb.of_mem move.incoming⟩
    · exact ⟨_,last,wr.symm ▸ Nb.of_mem' move.outgoing⟩
    · exact ⟨_,first,ws.symm ▸ run.left.symm⟩
    · exact ⟨_,last,ws.symm ▸ run.right.symm⟩

end LegMove

namespace MoveFamily

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X) (o : Oriented G) (clean : NoGoodRun G K)
    (C : ArcPin.ArcSet)

theorem piece_witness {p : GatePiece} (hp : p ∈ (F.clusterGate o clean C).pieces) :
    ∃ m ∈ F.moves, m.old ∈ C ∧ p = m.gate G := by
  obtain ⟨m,hm,eq⟩ := mem_image.1 hp
  exact ⟨m,m.property,(mem_filter.1 hm).2,eq.symm⟩

theorem piece_member {m : LegMove} (moved : m ∈ F.moves) (inC : m.old ∈ C) :
    m.gate G ∈ (F.clusterGate o clean C).pieces := by
  let t : F.moves := ⟨m,moved⟩
  have take : t ∈ F.moves.attach.filter (fun x => x.val.old ∈ C) := mem_filter.2 ⟨mem_attach ..,inC⟩
  exact mem_image_of_mem _ take

def gateCut := supp C ∪ (F.clusterGate o clean C).privateSites

def gateShape := (F.clusterGate o clean C).shape (supp C)

theorem gate_inside (sub : C ⊆ F.graph) : F.gateCut o clean C ⊆ supp G := by
  apply union_subset ((supp_mono sub).trans (F.support.trans sdiff_subset))
  intro w hw
  obtain ⟨p,hp,inside⟩ := mem_biUnion.1 hw
  obtain ⟨m,hm,_,rfl⟩ := F.piece_witness o clean C hp
  exact (F.valid m hm).arm_mem ((m.inner_gate G) ▸ inside)

theorem gate_boundary {p : GatePiece} (inside : p ∈ (F.gateShape o clean C).pieces) {w : ℕ}
    (label : w ∈ p.labels) (outside : w ∉ F.gateCut o clean C) : OuterAt G (F.gateCut o clean C) w := by
  refine ⟨outside,?_⟩
  rcases mem_union.1 inside with marked | regular
  · obtain ⟨m,hm,_,rfl⟩ := F.piece_witness o clean C marked
    obtain ⟨a,ha,near⟩ := (F.valid m hm).label_incidence o label
    exact ⟨a,mem_union_right _ (mem_biUnion.2 ⟨m.gate G,marked,(m.inner_gate G).symm ▸ ha⟩),near⟩
  · obtain ⟨⟨x,y⟩,raw,rfl⟩ := mem_image.1 regular
    obtain ⟨pure,near⟩ := mem_filter.1 raw
    have edge : (x,y) ∈ G := del_subset pure
    have locations : x ∈ supp C ∨ y ∈ supp C := near
    have off : w ∉ supp C := fun h => outside (mem_union_left _ h)
    by_cases xIn : x ∈ supp C <;> by_cases yIn : y ∈ supp C <;>
      simp [GateArms.boundaryPiece,xIn,yIn,GatePiece.labels] at label
    · exact (label.elim (fun h => off (h.symm ▸ xIn)) (fun h => off (h.symm ▸ yIn))).elim
    · rcases label with wx | wy
      · exact (off (wx.symm ▸ xIn)).elim
      · exact ⟨x,mem_union_left _ xIn,wy.symm ▸ Nb.of_mem' edge⟩
    · rcases label with wy | wx
      · exact (off (wy.symm ▸ yIn)).elim
      · exact ⟨y,mem_union_left _ yIn,wx.symm ▸ Nb.of_mem edge⟩
    · exact (locations.elim xIn yIn).elim

end MoveFamily

/-- The two short internal routes allowed in an arc request. Endpoints may
have additional neighbours elsewhere in the graph. -/
def GateShort (G : ArcPin.ArcSet) (X : Finset ℕ) (v w : ℕ) : Prop :=
  (∃ a ∈ X, Nb G v a ∧ Nb G w a) ∨ ∃ a ∈ X, ∃ b ∈ X, Nb G v a ∧ Nb G a b ∧ Nb G b w

theorem GateShort.no_edge {G : ArcPin.ArcSet} {X : Finset ℕ} {v w : ℕ} (h : GateShort G X v w)
    (girth : Girth5 G) (vOut : v ∉ X) (wOut : w ∉ X) : ¬ Nb G v w := by
  rcases h with ⟨a,_,va,wa⟩ | ⟨a,ha,b,hb,va,ab,bw⟩
  · exact girth.three v a w va wa.symm
  · exact fun edge => girth.four v a b w (fun eq => vOut (eq.symm ▸ hb)) (fun eq => wOut (eq ▸ ha))
      va ab bw edge.symm

end Seven
