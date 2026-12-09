module

public import Draft.Core.ClusterCrossing
public import Draft.Core.CutPorts
public import Draft.Core.ForcedEqualSquare
public import Draft.Core.TwinTips
public import Draft.Core.ObstructionClusters

@[expose] public section

/-!
# Two obstructions meeting at a vertex have equal support

The two crossing arcs force equality of the colours on the inside ports.
A fresh directed path turns that equality into a pair of common
neighbours. The two unsaturated vertices of the first obstruction could
then both be restored after a proper deletion, contradicting its failure
to map.
-/

namespace Seven

open Finset

variable {G H S T : ArcPin.ArcSet} {n : ℕ}

/-- The containment direction of Lemma 3.2(a). -/
theorem CoreFailure.support_of_meeting (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (noMap : Stmt.ObstructionNoMap) (attach : ObstructionAttachment) (tips : ObstructionTipSquare)
    (o : Oriented H) (d : Subcubic H) (small : (supp H).card < (supp G).card)
    (first : Obstruction S) (second : Obstruction T) (sH : S ⊆ H) (tH : T ⊆ H)
    {v : ℕ} (vS : v ∈ supp S) (vT : v ∈ supp T) : supp T ⊆ supp S := by
  intro w wT
  by_contra wS
  obtain ⟨c,_,_,ind⟩ := first.crossing_cut attach noMap second sH tH o d vT vS wT wS
  obtain ⟨P⟩ := CutPorts.of_card_two c
  have minDegree := first.degree_at_least_two noMap (o.mono sH) P.aIn
  obtain ⟨ab,roomA,roomB⟩ := P.thin tH sH o d minDegree
  obtain ⟨f,outside⟩ := second.maps_cut_del vT vS
  have forced (g) (map : QMap (inside T (supp S)) g) : g P.a = g P.b := by
    by_contra different
    exact noMap T second (maps_of_two_cut map outside P.cover (Or.inl different))
  let U := supp T ∩ supp S
  have aU : P.a ∈ U := mem_inter.2 ⟨P.first.nb.left_mem,P.aIn⟩
  have bU : P.b ∈ U := mem_inter.2 ⟨P.second.nb.left_mem,P.bIn⟩
  have less : U ⊂ supp T := lt_of_le_of_ne inter_subset_left fun eq =>
    wS (mem_inter.1 (show w ∈ U from eq.symm ▸ wT)).2
  have size : U.card + 1 < (supp G).card := by
    have k := card_lt_card less
    have t := card_le_card (supp_mono tH)
    omega
  have iH := ind.trans sH
  obtain ⟨i,j,ij,ai,bi,aj,bj⟩ := h.square_of_forced_equal theoremS noMap tips
    (o.mono iH) (d.mono iH) supp_inside aU bU ab size ((deg_mono ind P.a).trans roomA)
    ((deg_mono ind P.b).trans roomB) (second.maps_cut_inside wT wS) forced
  exact noMap S first (TwinTips.maps (o.mono sH) ab ij roomA roomB
    (ai.mono ind) (aj.mono ind) (bi.mono ind) (bj.mono ind)
    (first.maps_cut_del P.aIn (mem_singleton_self P.a)) (first.maps_cut_del P.bIn (mem_singleton_self P.b)))

/-- Equal support already follows from a common vertex. -/
theorem CoreFailure.common_support_at_vertex (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (noMap : Stmt.ObstructionNoMap) (attach : ObstructionAttachment) (tips : ObstructionTipSquare)
    (o : Oriented H) (d : Subcubic H) (small : (supp H).card < (supp G).card)
    (first : Obstruction S) (second : Obstruction T) (sH : S ⊆ H) (tH : T ⊆ H)
    {v : ℕ} (vS : v ∈ supp S) (vT : v ∈ supp T) : supp S = supp T :=
  Subset.antisymm (h.support_of_meeting theoremS noMap attach tips o d small second first tH sH vT vS)
    (h.support_of_meeting theoremS noMap attach tips o d small first second sH tH vS vT)

/-- The support premise of the canonical arc-cluster construction. -/
theorem CoreFailure.cluster_support (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (noMap : Stmt.ObstructionNoMap) (attach : ObstructionAttachment) (tips : ObstructionTipSquare)
    (o : Oriented H) (d : Subcubic H) (small : (supp H).card < (supp G).card) :
    ObstructionClusters.CommonSupport H := by
  intro s t shared
  obtain ⟨e,es,et⟩ := shared
  obtain ⟨sH,bs⟩ := ObstructionClusters.mem_copies.1 s.property
  obtain ⟨tH,bt⟩ := ObstructionClusters.mem_copies.1 t.property
  exact h.common_support_at_vertex theoremS noMap attach tips o d small bs bt sH tH
    (fst_mem_supp es) (fst_mem_supp et)

end Seven
