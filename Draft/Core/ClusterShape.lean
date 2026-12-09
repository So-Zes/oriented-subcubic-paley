module

public import Draft.Core.BicliqueFrame
public import Draft.Core.ClusterExchange
public import Draft.Core.CommonSupport

@[expose] public section

/-!
# Classification of a nonsingle obstruction cluster

Two unequal obstructions on a common support exchange one edge. Their
tip frames identify all six vertices and nine underlying edges of the
isolated component. Each canonical cluster is consequently either one
obstruction or an oriented complete bipartite graph of order six.
-/

namespace Seven

open Finset

variable {G H S T : ArcPin.ArcSet} {n : ℕ}

theorem obstruction_biclique (noMap : Stmt.ObstructionNoMap) (attach : ObstructionAttachment)
    (tips : ObstructionTipSquare) (o : Oriented H) (d : Subcubic H)
    (first : Obstruction S) (second : Obstruction T) (sH : S ⊆ H) (tH : T ⊆ H)
    (span : supp S = supp T) (ne : S ≠ T) :
    ∃ B : BicliqueFrame (inside H (supp S)), B.sites = supp S ∧ cut H (supp S) = ∅ := by
  let C := inside H (supp S)
  have oc : Oriented C := o.mono inside_subset
  have dc : Subcubic C := d.mono inside_subset
  obtain ⟨⟨E⟩,isolated⟩ := Completion.exchange attach noMap first second sH tH o d span ne
  obtain ⟨⟨rz,rw'⟩,rl,_⟩ := E.endpoint_rooms dc
  have zT := fst_mem_supp E.in_second
  have wT := snd_mem_supp E.in_second
  have lS := fst_mem_supp E.in_first
  have os := o.mono sH
  obtain ⟨F⟩ := TipFrame.of_obstruction noMap tips first os (d.mono sH) (span.ge zT) rz
  obtain ⟨J⟩ := TipFrame.of_obstruction noMap tips first os (d.mono sH) (span.ge wT) rw'
  have tC : T ⊆ C := (subset_insert E.removed T).trans E.second_eq.ge
  have sC : S ⊆ C := (subset_insert E.extra S).trans E.first_eq.ge
  have extra : E.extra ∈ C := tC E.in_second
  have different := oc.ne_of_nb (Nb.of_mem extra)
  have new := E.no_old oc
  have meeting := F.meet_of_replacement J first second noMap tips (oc.mono E.first_eq.ge)
    (tC.trans E.first_eq.le) E.in_second new rz rw' (span.le lS) rl
  have frame := F.biclique J first noMap os different new rz rw' meeting
  obtain ⟨B⟩ : Nonempty (BicliqueFrame C) :=
    Eq.mpr (congrArg (fun A => Nonempty (BicliqueFrame A)) E.first_eq) frame
  have same : supp C = supp S := Subset.antisymm (supp_inside.trans inter_subset_right) (supp_mono sC)
  have site : B.z ∈ B.sites := mem_union_left _ (mem_insert_self ..)
  have sites : B.sites ⊆ supp S := B.inside_support.trans same.le
  exact ⟨B,Subset.antisymm sites (B.support_of_closed first noMap sC oc dc (sites site) site),isolated⟩

namespace ObstructionClusters

/-- The multiple-obstruction alternative for the actual equivalence class.
In the first case inclusion-minimality identifies its unique obstruction. -/
theorem carrier_shape (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (noMap : Stmt.ObstructionNoMap) (attach : ObstructionAttachment) (tips : ObstructionTipSquare)
    (o : Oriented H) (d : Subcubic H) (small : (supp H).card < (supp G).card) (s : Member H) :
    carrier s = s.val ∨ ∃ B : BicliqueFrame (carrier s),
      B.sites = supp (carrier s) ∧ cut H (supp (carrier s)) = ∅ := by
  by_cases same : carrier s = s.val
  · exact Or.inl same
  have proper : s.val ⊂ carrier s := lt_of_le_of_ne (contains s) (Ne.symm same)
  obtain ⟨e,inCarrier,out⟩ := exists_of_ssubset proper
  obtain ⟨t,path,edge⟩ := mem_carrier.1 inCarrier
  have ne : s.val ≠ t.val := fun eq => out (eq.symm ▸ edge)
  have shared := h.cluster_support theoremS noMap attach tips o d small
  have span := support_of_joined shared path
  obtain ⟨sH,first⟩ := mem_copies.1 s.property
  obtain ⟨tH,second⟩ := mem_copies.1 t.property
  obtain ⟨B,sites,isolated⟩ := obstruction_biclique noMap attach tips o d first second sH tH span ne
  have all := carrier_support shared s
  have complete : carrier s = inside H (supp s.val) := by
    apply Subset.antisymm
    · exact fun _ he => mem_inside.2 ⟨subset s he,all ▸ fst_mem_supp he,all ▸ snd_mem_supp he⟩
    · obtain ⟨⟨E⟩,_⟩ := Completion.exchange attach noMap first second sH tH o d span ne
      rw [E.first_eq]
      exact insert_subset (mem_carrier.2 ⟨t,path,E.in_second⟩) (contains s)
  refine Or.inr ?_
  rw [all,complete]
  exact ⟨B,sites,isolated⟩

end ObstructionClusters
end Seven
