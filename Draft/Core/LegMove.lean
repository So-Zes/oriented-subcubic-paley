module

public import Draft.Core.LegPorts
public import Draft.Core.PinPullback

@[expose] public section

/-!
# A single physical replacement in a selected leg reduction

The move records q, both arms (coincident for a single mark), r, and their
tree sites. Its shore arc is r→q. Keeping the first or the last arm of a
run gives the two equal-sense versions of its elementary pin.
-/

namespace Seven

structure LegMove where
  left : ℕ
  first : ℕ
  last : ℕ
  right : ℕ
  firstSite : ℕ
  lastSite : ℕ
  apart : left ≠ right
  deriving DecidableEq

namespace LegMove

def old (m : LegMove) := (m.right,m.left)

def arms (m : LegMove) : Finset ℕ := {m.first,m.last}

def pin (m : LegMove) (keepFirst : Bool) : ArcPin :=
  if m.first = m.last then ⟨m.right,m.left,m.first,false,true,m.apart.symm⟩
  else if keepFirst then ⟨m.right,m.left,m.first,true,true,m.apart.symm⟩
  else ⟨m.right,m.left,m.last,false,false,m.apart.symm⟩

@[simp] theorem pin_old (m : LegMove) (s : Bool) : (m.pin s).old = m.old := by
  cases s <;> by_cases h : m.first = m.last <;> simp [pin,ArcPin.old,old,h]

theorem pin_arm (m : LegMove) (s : Bool) : (m.pin s).middle ∈ m.arms := by
  cases s <;> by_cases h : m.first = m.last <;> simp [pin,arms,h]

/-- The ambient stars at the removed arm or arms of a move. -/
structure Valid (m : LegMove) (G : ArcPin.ArcSet) (K X : Finset ℕ) : Prop where
  incoming : (m.left,m.first) ∈ G
  outgoing : (m.last,m.right) ∈ G
  firstIn : m.first ∈ X
  lastIn : m.last ∈ X
  leftOut : m.left ∉ X
  rightOut : m.right ∉ X
  shape : (m.first = m.last ∧ m.firstSite = m.lastSite ∧ m.firstSite ∈ K ∧ m.first ∉ K ∧
      Star G m.first m.firstSite m.left m.right) ∨
    (ArmRun G K m.firstSite m.first m.last m.lastSite ∧
      Star G m.first m.firstSite m.last m.left ∧ Star G m.last m.lastSite m.first m.right)

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {m : LegMove}

theorem Valid.removed (move : m.Valid G K X) : m.arms ⊆ X := by
  intro w hw
  rcases Finset.mem_insert.1 hw with rfl | h
  · exact move.firstIn
  · exact (Finset.mem_singleton.1 h).symm ▸ move.lastIn

/-- No old arc of either direction joins the two ends of a shore move. -/
theorem Valid.remote (move : m.Valid G K X) (girth : Girth5 G) : ¬ Nb G m.left m.right := by
  rcases move.shape with ⟨eq,_,_,_,_⟩ | ⟨run,_,_⟩
  · exact girth.three _ _ _ (Nb.of_mem move.incoming) (eq.symm ▸ Nb.of_mem move.outgoing)
  · exact fun close => girth.four m.left m.first m.last m.right (fun h => move.leftOut (h.symm ▸ move.lastIn))
      (fun h => move.rightOut (h ▸ move.firstIn)) (Nb.of_mem move.incoming) (Nb.of_mem run.middle)
      (Nb.of_mem move.outgoing) close.symm

theorem Valid.ends_support (move : m.Valid G K X) : m.left ∈ supp G ∧ m.right ∈ supp G :=
  ⟨(Nb.of_mem move.incoming).left_mem,(Nb.of_mem move.outgoing).right_mem⟩

end LegMove

/-- All the physical marking operations of one reduced graph. Its deletion set
can contain retained-path sites and a shared arm with no replacement edge. -/
structure MoveFamily (G : ArcPin.ArcSet) (K X : Finset ℕ) where
  moves : Finset LegMove
  valid : ∀ m ∈ moves, m.Valid G K X
  private_arms : ∀ m ∈ moves, ∀ n ∈ moves, ∀ a ∈ m.arms, a ∈ n.arms → m = n

namespace MoveFamily

variable {G : ArcPin.ArcSet} {K X : Finset ℕ}

def graph (F : MoveFamily G K X) := del G X ∪ F.moves.image LegMove.old

theorem support (F : MoveFamily G K X) : supp F.graph ⊆ supp G \ X := by
  rw [graph,supp_union]
  apply Finset.union_subset supp_del
  intro x hx
  obtain ⟨y,edge | edge⟩ := mem_supp.1 hx
  · obtain ⟨m,hm,eq⟩ := Finset.mem_image.1 edge
    have e : m.right = x := (Prod.mk.inj eq).1
    exact e ▸ Finset.mem_sdiff.2 ⟨(F.valid _ hm).ends_support.2,(F.valid _ hm).rightOut⟩
  · obtain ⟨m,hm,eq⟩ := Finset.mem_image.1 edge
    have e : m.left = x := (Prod.mk.inj eq).2
    exact e ▸ Finset.mem_sdiff.2 ⟨(F.valid _ hm).ends_support.1,(F.valid _ hm).leftOut⟩

theorem reserve (F : MoveFamily G K X) {v : ℕ} (hv : v ∈ X) : supp F.graph ⊆ (supp G).erase v := by
  intro z hz
  obtain ⟨old,remote⟩ := Finset.mem_sdiff.1 (F.support hz)
  exact Finset.mem_erase.2 ⟨fun eq => remote (eq.symm ▸ hv),old⟩

theorem pin_sites (F : MoveFamily G K X) {m : LegMove} (hm : m ∈ F.moves) (s : Bool) :
    (m.pin s).middle ∈ X ∧ (m.pin s).middle ∈ supp G ∧ (m.pin s).middle ∉ supp F.graph := by
  have move := F.valid _ hm
  have arm := m.pin_arm s
  have inside := move.removed arm
  refine ⟨inside,?_,fun h => (Finset.mem_sdiff.1 (F.support h)).2 inside⟩
  rcases Finset.mem_insert.1 arm with h | h
  · exact h.symm ▸ (Nb.of_mem move.incoming).right_mem
  · exact (Finset.mem_singleton.1 h).symm ▸ (Nb.of_mem move.outgoing).left_mem

end MoveFamily
end Seven
