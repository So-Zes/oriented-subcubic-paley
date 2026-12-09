module

public import Draft.Core.ReversedLegs
public import Draft.Core.SelectedWordSigns
public import Draft.Core.ForkContacts

@[expose] public section

/-! # The same physical fork read from its other endpoint -/

namespace Seven.LegCut

open Finset

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G}
local notation "N" => u :: (mid++[w])
local notation "B" => w :: (mid.reverse++[u])
local notation "D" => mid.length+1

noncomputable abbrev fullSelection (legs : TreeLegs G K u w mid br) (girth : Girth5 G)
    (complete : (legs.runIndex girth).FullRuns) : (legs.runIndex girth).Selection := .full complete

noncomputable abbrev backwardsSelection (legs : TreeLegs G K u w mid br) (girth : Girth5 G)
    (complete : (legs.runIndex girth).FullRuns) : (legs.backwards.runIndex girth).Selection :=
  fullSelection legs.backwards girth (legs.reversed_full girth complete)

variable (complete : (legs.runIndex girth).FullRuns)
local notation "forwardChoice" => fullSelection legs girth
local notation "reverseChoice" => backwardsSelection legs girth
local notation "S" => fullSelection legs girth complete
local notation "U" => backwardsSelection legs girth complete

include legs girth complete

theorem backwards_nodes :
    nodes (legs:=legs.backwards) (girth:=girth) (reverseChoice complete) =
      (nodes (legs:=legs) (girth:=girth) (forwardChoice complete)).reverse :=
  (TreeLegs.reverse_nodes u w mid).symm

theorem backwards_sites :
    sites (legs:=legs.backwards) (girth:=girth) (reverseChoice complete) =
      sites (legs:=legs) (girth:=girth) (forwardChoice complete) := by
  calc
    _ = (nodes (legs:=legs.backwards) (girth:=girth) U).toFinset := (nodes_sites U).symm
    _ = (nodes (legs:=legs) (girth:=girth) S).reverse.toFinset :=
      congrArg List.toFinset (backwards_nodes (legs:=legs) (girth:=girth) complete)
    _ = _ := List.toFinset_reverse.trans (nodes_sites (legs:=legs) (girth:=girth) S)

theorem full_arms : arms (legs:=legs) (girth:=girth) (forwardChoice complete)=legArms G K N := by
  apply Finset.ext
  intro z
  rw [mem_arms (legs:=legs) (girth:=girth) S]
  refine ⟨And.left,fun h => ?_⟩
  obtain ⟨a,ha,nb⟩ := (mem_legArms.1 h).2
  exact ⟨h,Or.inl ⟨a,ha,trivial,nb⟩⟩

theorem backwards_arms :
    arms (legs:=legs.backwards) (girth:=girth) (reverseChoice complete) =
      arms (legs:=legs) (girth:=girth) (forwardChoice complete) := by
  calc
    _ = legArms G K B := full_arms (legs:=legs.backwards) (girth:=girth) (legs.reversed_full girth complete)
    _ = legArms G K N := TreeLegs.reversed_arms
    _ = _ := (full_arms (legs:=legs) (girth:=girth) complete).symm

theorem backwards_extent : (reverseChoice complete).extent = (forwardChoice complete).extent := by
  change mid.reverse.length+1=D
  rw [List.length_reverse]

theorem backwards_pos {z : ℕ}
    (member : z ∈ sites (legs:=legs) (girth:=girth) (forwardChoice complete)) :
    pos (legs:=legs.backwards) (girth:=girth) (reverseChoice complete) z =
      (forwardChoice complete).extent - pos (legs:=legs) (girth:=girth) (forwardChoice complete) z :=
  legs.reversed_index ((mem_sites (legs:=legs) (girth:=girth) S _).1 member).1

theorem backwards_site {i : ℕ} (hi : i ≤ (forwardChoice complete).extent) :
    atIndex (legs:=legs.backwards) (girth:=girth) (reverseChoice complete) i =
      atIndex (legs:=legs) (girth:=girth) (forwardChoice complete) ((forwardChoice complete).extent-i) := by
  change routeEntry B i=routeEntry N ((D)-i)
  have size : (N).length=(D)+1 := by simp
  change i ≤ D at hi
  rw [←TreeLegs.reverse_nodes,routeEntry,routeEntry,getElem!_pos _ i (by rw [List.length_reverse,size]; omega),
    getElem!_pos _ ((D)-i) (by omega),List.getElem_reverse]
  simp only [size,Nat.add_sub_cancel]

theorem backwards_range {d b : ℕ} (range : (forwardChoice complete).range=.fork d b) : (reverseChoice complete).range=.fork d (d-b) := by
  cases br with
  | none => contradiction
  | some pair =>
    obtain ⟨x,q⟩ := pair
    obtain ⟨rfl,rfl⟩ := PinRange.fork.inj (show PinRange.fork (D) ((N).idxOf x)=.fork d b from range)
    change PinRange.fork (mid.reverse.length+1) ((B).idxOf x)=_
    rw [List.length_reverse,legs.reversed_index (by simp [legs.shape.1])]

omit legs girth complete in
private theorem head_reflection (length i j : ℕ) (hi : i≤length) (hj : j≤length)
    (atLeaf : i=j ∨ min i j=0 ∨ max i j=length)
    (available : 0<(if min i j=0 then max i j else min i j) ∧
      (if min i j=0 then max i j else min i j)<length) :
    (if min (length-i) (length-j)=0 then decide (length-j≤length-i) else decide (length-i≤length-j)) =
      (if min i j=0 then decide (j ≤ i) else decide (i≤j)) := by
  by_cases order : i≤j
  · have back : length-j≤length-i := by omega
    simp only [min_eq_left order,max_eq_right order] at atLeaf available ⊢
    rw [min_eq_right back]
    split_ifs at * <;> simp only [decide_eq_decide] <;> omega
  · have back : length-i≤length-j := by omega
    have ji : j ≤ i := by omega
    simp only [min_eq_right ji,max_eq_left ji] at atLeaf available ⊢
    rw [min_eq_left back]
    split_ifs at * <;> simp only [decide_eq_decide] <;> omega

theorem backwards_head {d b : ℕ} (range : (forwardChoice complete).range=.fork d b)
    (T : MoveCatalog G K (sites (legs:=legs) (girth:=girth) (forwardChoice complete))
      (arms (legs:=legs) (girth:=girth) (forwardChoice complete)))
    (ctx : TreeContext G K) (sub : Subcubic G) (clean : NoGoodRun G K) {m : LegMove} (member : m ∈ T.family.moves)
    (allowed : (forwardChoice complete).range.Allows (place (legs:=legs) (girth:=girth) (forwardChoice complete) m)) : head (legs:=legs.backwards) (girth:=girth) (reverseChoice complete) m =
      head (legs:=legs) (girth:=girth) (forwardChoice complete) m := by
  obtain ⟨_,first,last⟩ := T.names _ member
  have f := backwards_pos complete first
  have l := backwards_pos complete last
  have x := (pos_spec S ((mem_sites (legs:=legs) (girth:=girth) S _).1 first).1).1
  have y := (pos_spec S ((mem_sites (legs:=legs) (girth:=girth) S _).1 last).1).1
  obtain ⟨size,_,_,_⟩ := fork_indices range
  have lim : d=(S).extent := size
  have interior := allowed
  rw [range] at interior
  have room : 0 < place (legs:=legs) (girth:=girth) S m ∧ place (legs:=legs) (girth:=girth) S m < (S).extent := ⟨interior.1,lim ▸ interior.2.1⟩
  rw [(places S m).1] at room
  have atLeaf : pos (legs:=legs) (girth:=girth) S m.firstSite=pos (legs:=legs) (girth:=girth) S m.lastSite ∨ min (pos (legs:=legs) (girth:=girth) S m.firstSite) (pos (legs:=legs) (girth:=girth) S m.lastSite)=0 ∨
      max (pos (legs:=legs) (girth:=girth) S m.firstSite) (pos (legs:=legs) (girth:=girth) S m.lastSite)=(S).extent := by
    by_cases single : m.first=m.last
    · have pair := ((T.family.valid _ member).shape.resolve_right (fun h => (ctx.oriented.ne h.1.middle) single))
      exact Or.inl (congrArg (pos (legs:=legs) (girth:=girth) S) pair.2.1)
    · have s := run_shape T ctx sub clean member single
      rw [range] at s
      rcases s with a | b | a
      exacts [Or.inr (Or.inl a.1),Or.inr (Or.inr (b.2.trans lim)),Or.inr (Or.inl a.1)]
  unfold head
  rw [f,l]
  exact head_reflection _ _ _ x y atLeaf room

theorem backwards_place {m : LegMove}
    (same : head (legs:=legs.backwards) (girth:=girth) (reverseChoice complete) m =
      head (legs:=legs) (girth:=girth) (forwardChoice complete) m)
    (member : m.keptSite (head (legs:=legs) (girth:=girth) (forwardChoice complete) m) ∈
      sites (legs:=legs) (girth:=girth) (forwardChoice complete)) :
    place (legs:=legs.backwards) (girth:=girth) (reverseChoice complete) m =
      (forwardChoice complete).extent - place (legs:=legs) (girth:=girth) (forwardChoice complete) m := by
  unfold place
  rw [same,backwards_pos complete member]

end Seven.LegCut
