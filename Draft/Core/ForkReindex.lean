module

public import Draft.Core.ForkLocalPositions
public import Draft.Core.ReverseLegOrder
public import Draft.Core.BackwardPhysicalWord

@[expose] public section

/-! # The same moves, branch phase and word segment read from the other leaf -/

namespace Seven.LegCut

open Finset PathWord

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} (complete : (legs.runIndex girth).FullRuns)
local notation "forwardChoice" => fullSelection legs girth
local notation "reverseChoice" => backwardsSelection legs girth
local notation "S" => forwardChoice complete
local notation "U" => reverseChoice complete
local notation "D" => RunIndex.Selection.extent (forwardChoice complete)
local notation "v" => atIndex S
local notation "v'" => atIndex U

include legs girth complete

theorem backwards_end_positions (T : MoveCatalog G K (sites (forwardChoice complete)) (arms (forwardChoice complete))) {m : LegMove} (hm : m ∈ T.family.moves) :
    lowSite (reverseChoice complete) m=D-highSite (forwardChoice complete) m ∧ highSite (reverseChoice complete) m=D-lowSite (forwardChoice complete) m := by
  obtain ⟨_,first,last⟩ := T.names _ hm
  have f := backwards_pos complete first
  have l := backwards_pos complete last
  by_cases ordered : pos S m.firstSite ≤ pos S m.lastSite
  · have rev := Nat.sub_le_sub_left ordered D
    simp only [lowSite,highSite,f,l,min_eq_left ordered,max_eq_right ordered,min_eq_right rev,max_eq_left rev,and_self]
  · have other : pos S m.lastSite ≤ pos S m.firstSite := by omega
    have rev := Nat.sub_le_sub_left other D
    simp only [lowSite,highSite,f,l,min_eq_right other,max_eq_left other,min_eq_left rev,max_eq_right rev,and_self]

theorem backwards_left (T : MoveCatalog G K (sites (forwardChoice complete)) (arms (forwardChoice complete))) (T' : MoveCatalog G K (sites (reverseChoice complete)) (arms (reverseChoice complete)))
    {ps : List ArcPin} (C : T.family.Choices ps) (C' : T'.family.Choices ps) (runs : C'.openRuns=C.openRuns)
    {b : ℕ} (hb : b ≤ D) : leftRuns (T:=T') C' (D-b)=rightRuns (T:=T) C b := by
  ext m
  simp only [leftRuns,rightRuns,mem_filter,runs]
  by_cases member : m ∈ C.openRuns
  · simp only [member,true_and]
    obtain ⟨_,whereAt⟩ := backwards_end_positions complete T (mem_filter.1 member).1
    rw [whereAt]
    obtain ⟨_,f,_⟩ := T.names _ (mem_filter.1 member).1
    have bound : lowSite S m ≤ D := (min_le_left ..).trans (inside_bound S f)
    omega
  · simp only [member,false_and]

theorem backwards_bond (ctx : TreeContext G K) {b : ℕ} (positive : 0<b) (inside : b<D) :
    RouteIndex.bond G v' (D-b-1)=RouteIndex.bond G v (b-1) := by
  have next := (full_index S ctx).next b (inside.trans_le (S).extent_le)
  have opposite := (sarc_dir next).symm.eq_dir ctx.oriented
  have turn := (internal_signs S ctx positive inside next.symm).2
  unfold RouteIndex.bond
  rw [backwards_site complete (by omega : D-b-1 ≤ D),backwards_site complete (by omega : D-b-1+1 ≤ D),
    show D-(D-b-1)=b+1 by omega,show D-(D-b-1+1)=b by omega]
  exact opposite.symm.trans turn.symm

theorem backwards_path (ctx : TreeContext G K) {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes (forwardChoice complete)) :
    OpenWord.backward last (signedPath G last xs)=signedPath G u (w::mid.reverse) := by
  have expected : xs++[last]=(u::mid)++[w] := order
  obtain ⟨names,ends⟩ := List.append_inj' expected rfl
  have endName : last=w := List.singleton_inj.1 ends
  subst xs
  subst last
  exact reverse_signed G ctx.oriented u w mid (legs.route.chain.imp (fun _ _ h => h.2.2.1.nb))

end Seven.LegCut
