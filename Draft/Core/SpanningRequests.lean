module

public import Draft.Core.OneArcFourPole
public import Draft.Core.ObstructionCompletion
public import Draft.Core.DirectRequests

@[expose] public section

/-!
# The spanning obstruction in a four-pole with two directed requests

If all boundary vertices have been used, an omitted part of the exterior
has no edges to the deleted patch. Its original cut gives at least three
attachment edges, contradicting the obstruction cut bound.
-/

namespace Seven

variable {G J S : Finset (ℕ × ℕ)} {X Y : Finset ℕ} {e f : ℕ × ℕ}

/-- Every original edge leaving the omitted part of the exterior stays in
the replacement and crosses the occupied part. -/
theorem cut_omitted_subset (ports : outerPorts G X ⊆ Y)
    (kept : del G X ⊆ J) : cut G ((supp G \ X) \ Y) ⊆ cut J Y := by
  let T := (supp G \ X) \ Y
  have cross {u v : ℕ} (uT : u ∈ T) (vT : v ∉ T) (nb : Nb G u v) : v ∈ Y ∧ v ∉ X := by
    obtain ⟨uB,uY⟩ := Finset.mem_sdiff.1 uT
    have vX : v ∉ X := fun vx => uY (ports (mem_outerPorts.2 ⟨(Finset.mem_sdiff.1 uB).2,v,vx,nb⟩))
    exact ⟨Classical.byContradiction fun vy => vT (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2
      ⟨nb.right_mem,vX⟩,vy⟩), vX⟩
  intro a ha
  obtain ⟨edge,diff⟩ := mem_cut.1 ha
  change ¬ (a.1 ∈ T ↔ a.2 ∈ T) at diff
  by_cases left : a.1 ∈ T
  · have right : a.2 ∉ T := fun ht => diff ⟨fun _ => ht,fun _ => left⟩
    have hit := cross left right (Or.inl edge)
    have out := Finset.mem_sdiff.1 left
    exact mem_cut.2 ⟨kept (mem_del.2 ⟨edge,(Finset.mem_sdiff.1 out.1).2,hit.2⟩),
      fun eq => out.2 (eq.2 hit.1)⟩
  · have right : a.2 ∈ T := Classical.byContradiction fun ht =>
      diff ⟨fun h => (left h).elim,fun h => (ht h).elim⟩
    have hit := cross right left (Or.inr edge)
    have out := Finset.mem_sdiff.1 right
    exact mem_cut.2 ⟨kept (mem_del.2 ⟨edge,hit.2,(Finset.mem_sdiff.1 out.1).2⟩),
      fun eq => out.2 (eq.1 hit.1)⟩

theorem exterior_spanning (three : ∀ Z ⊂ supp G, Z.Nonempty → 3 ≤ (cut G Z).card)
    (sub : X ⊆ supp G) (nonempty : X.Nonempty) (old : Y ⊆ supp G \ X)
    (ports : outerPorts G X ⊆ Y) (kept : del G X ⊆ J) (few : (cut J Y).card ≤ 2) :
    Y = supp G \ X := by
  by_contra ne
  have proper := Finset.ssubset_iff_subset_ne.2 ⟨old,ne⟩
  have omitted := Finset.sdiff_nonempty_of_card_lt_card (Finset.card_lt_card proper)
  obtain ⟨x,hx⟩ := nonempty
  have small : (supp G \ X) \ Y ⊂ supp G :=
    (Finset.ssubset_iff_of_subset (Finset.sdiff_subset.trans Finset.sdiff_subset)).2
      ⟨x,sub hx,fun h => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h).1).2 hx⟩
  have bound := three _ small omitted
  have := Finset.card_le_card (cut_omitted_subset ports kept)
  omega

theorem C4C.two_arc_obstruction (h : C4C G) (sound : Stmt.ObstructionNoMap)
    (attachment : ObstructionAttachment) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (ports : outerPorts G X ⊆ supp {e,f}) (old : supp S ⊆ supp G \ X)
    (bad : Obstruction S) (inc : S ⊆ del G X ∪ {e,f}) (o : Oriented (del G X ∪ {e,f}))
    (d : Subcubic (del G X ∪ {e,f})) :
    PairTable.BetaRim G X e ∨ PairTable.BetaRim G X f ∨ supp S = supp G \ X ∧ {e,f} ⊆ S := by
  have single {a b : ℕ × ℕ} (all : S ⊆ del G X ∪ {a,b}) (missing : b ∉ S) :
      PairTable.BetaRim G X a := by
    apply h.one_arc_obstruction sound sub large old bad
    intro z hz
    rcases Finset.mem_union.1 (all hz) with orig | added
    · exact Finset.mem_insert_of_mem orig
    · rcases Finset.mem_insert.1 added with same | same
      · exact Finset.mem_insert.2 (Or.inl same)
      · exact (missing (Finset.mem_singleton.1 same ▸ hz)).elim
  by_cases he : e ∈ S
  · by_cases hf : f ∈ S
    · have both : {e,f} ⊆ S := Finset.insert_subset he (Finset.singleton_subset_iff.2 hf)
      exact Or.inr (Or.inr ⟨exterior_spanning h.three sub (Finset.card_pos.1 (by omega)) old
        (ports.trans (supp_mono both)) Finset.subset_union_left (attachment S _ bad inc d o), both⟩)
    · exact Or.inl (single inc hf)
  · exact Or.inr (Or.inl (single (by simpa only [Finset.pair_comm f e] using inc) he))

theorem CoreFailure.fourPole_two_arcs {n : ℕ} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (sound : Stmt.ObstructionNoMap) (attachment : ObstructionAttachment)
    (sub : X ⊆ supp G) (large : 2 ≤ X.card) (ports : outerPorts G X ⊆ supp {e,f})
    (sep : SeparatePorts {e,f}) (ne : ∀ p ∈ ({e,f} : Finset _), p.1 ≠ p.2)
    (outer : ∀ p ∈ ({e,f} : Finset _), ∀ v ∈ portPair p, OuterAt G X v)
    (opp : ∀ p ∈ ({e,f} : Finset _), (p.2,p.1) ∉ G) :
    Maps (del G X ∪ {e,f}) ∨ PairTable.BetaRim G X e ∨ PairTable.BetaRim G X f ∨
      ∃ S ⊆ del G X ∪ {e,f}, Obstruction S ∧ supp S = supp G \ X ∧ {e,f} ⊆ S := by
  let J := del G X ∪ {e,f}
  by_cases good : Maps J
  · exact Or.inl good
  · obtain ⟨o,d,ext⟩ := legal_direct_requests h.graph.oriented h.subcubic sep ne outer opp
    have size := Finset.card_le_card ext
    have removed := Finset.card_sdiff_add_card_eq_card sub
    obtain ⟨S,inc,bad⟩ := h.obstruction_smaller s o d (by omega) good
    rcases h.graph.two_arc_obstruction sound attachment sub large ports ((supp_mono inc).trans ext)
        bad inc o d with first | second | spanning
    · exact Or.inr (Or.inl first)
    · exact Or.inr (Or.inr (Or.inl second))
    · exact Or.inr (Or.inr (Or.inr ⟨S,inc,bad,spanning⟩))

end Seven
