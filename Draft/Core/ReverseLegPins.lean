module

public import Draft.Core.ReverseLegOrder
public import Draft.Core.LegReductionData

@[expose] public section

/-! # Reversing the route preserves each admissible family of physical pins -/

namespace Seven.LegCut

open Finset InducedClusters

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G}
local notation "P" => legs.runIndex girth
variable (complete : (legs.runIndex girth).FullRuns)
local notation "forwardChoice" => fullSelection legs girth
local notation "reverseChoice" => backwardsSelection legs girth
local notation "S" => forwardChoice complete
local notation "U" => reverseChoice complete

private theorem reflected_distance {D x y : ℕ} (hx : x≤D) (hy : y≤D) : Nat.dist (D-x) (D-y)=Nat.dist x y := by
  simp only [Nat.dist]
  omega

include legs girth complete

theorem backwards_admissible {d b : ℕ} (range : (forwardChoice complete).range=.fork d b)
    (T : MoveCatalog G K (sites (forwardChoice complete)) (arms (forwardChoice complete))) (T' : MoveCatalog G K (sites (reverseChoice complete)) (arms (reverseChoice complete)))
    (moves : T'.family.moves=T.family.moves) (graph : T'.family.graph=T.family.graph)
    (ctx : TreeContext G K) (sub : Subcubic G) (clean : NoGoodRun G K) (hK : K ⊆ supp G)
    (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph) (same : SameSupport T.family.graph)
    {ps : List ArcPin} (ok : (reduction T ctx sub clean hK oH dH same).Admissible ps) :
    (reduction T' ctx sub clean hK (graph.symm ▸ oH) (graph.symm ▸ dH) (graph.symm ▸ same)).Admissible ps := by
  classical
  let A := slots T ctx
  let B := slots T' ctx
  have reverseRange := backwards_range complete range
  obtain ⟨dEq,_,bIn,_⟩ := fork_indices range
  have size : (S).extent=d := dEq.symm
  have read (p : ArcPin) (hp : p ∈ ps) : p ∈ B.elements \ B.forbiddenPins (U).range ∧
      B.position p=d-A.position p ∧ A.position p≤d := by
    obtain ⟨m,hm,rfl,allowed⟩ := A.usable (ok.usable p hp)
    have opposite := backwards_head complete range T ctx sub clean hm allowed
    have pin : B.pin m=A.pin m := congrArg m.pin opposite
    obtain ⟨_,mf,ml⟩ := T.names _ hm
    have member : m.keptSite (head S m) ∈ sites S := by
      cases side : head S m with
      | false => exact ml
      | true => exact mf
    have target := backwards_place complete opposite member
    rw [size] at target
    have expected : B.pos m=d-A.pos m := target
    have at' : m ∈ T'.family.moves := moves.symm ▸ hm
    have right : (U).range.Allows (B.pos m) := by
      rw [range] at allowed
      rw [reverseRange,expected]
      obtain ⟨positive,inside,far⟩ :
          0 < A.pos m ∧ A.pos m < d ∧ 2 ≤ Nat.dist (A.pos m) b := allowed
      refine ⟨Nat.sub_pos_of_lt inside,Nat.sub_lt (positive.trans inside) positive,?_⟩
      simpa only [reflected_distance inside.le bIn.le] using far
    have usable : B.pin m ∈ B.elements \ B.forbiddenPins (U).range := mem_sdiff.2
      ⟨mem_image_of_mem B.pin at',by
        intro bad
        obtain ⟨t,ht,eq⟩ := mem_image.1 bad
        have equal := T'.family.pin_inj B.keep (mem_filter.1 ht).1 at' eq
        exact (mem_filter.1 ht).2 (equal.symm ▸ right)⟩
    refine ⟨pin ▸ usable,?_,?_⟩
    · rw [←pin,B.pin_position at',pin,A.pin_position hm,expected]
    · rw [range] at allowed
      rw [A.pin_position hm]
      exact allowed.2.1.le
  refine ⟨fun p hp => (read p hp).1,fun p hp => B.allows (read p hp).1,?_,?_,ok.independent⟩
  · apply ok.spaced.imp_of_mem
    intro p q hp hq sep
    obtain ⟨_,eq,pBound⟩ := read p hp
    obtain ⟨_,eq',qBound⟩ := read q hq
    change 2≤Nat.dist (B.position p) (B.position q)
    rwa [eq,eq',reflected_distance pBound qBound]
  · intro p hp
    change ∃ i : Index T'.family.graph, p.old ∈ cluster i ∧ p.Effective (cluster i)
    rw [graph]
    exact ok.clustered p hp

end Seven.LegCut
