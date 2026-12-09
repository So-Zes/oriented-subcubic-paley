module

public import Draft.Core.ShapeNames
public import Draft.Core.EndPieces

@[expose] public section

/-!
# Models for the two short closures of a chain

Names of unused subdivision vertices may be chosen outside the graph. The
intersection of the two actual supports enforces all remaining inequalities,
including distinct subdivision vertices when both ends are paths.
-/

namespace Seven
namespace ChainEnds

open PairTable

private theorem fresh_name (U : Finset ℕ) : ∃ z, z ∉ U := by
  refine ⟨U.sup id + 1, fun h => ?_⟩
  have k := Finset.le_sup (f := id) h
  change U.sup id + 1 ≤ U.sup id at k
  omega

theorem closing_data {C : Finset (ℕ × ℕ)} {x y : ℕ} (cl : Closing C x y) (U : Finset ℕ) :
    ∃ z r l, C = (closing x y z r l).toFinset ∧ z ≠ x ∧ z ≠ y ∧ (z ∈ supp C ∨ z ∉ U) := by
  obtain ⟨m, hm⟩ := fresh_name (insert x (insert y U))
  simp only [Finset.mem_insert, not_or] at hm
  rcases cl with rfl | rfl | ⟨z, zx, zy, rfl | rfl⟩
  · exact ⟨m, false, false, by simp [closing], hm.1, hm.2.1, Or.inr hm.2.2⟩
  · exact ⟨m, true, false, by simp [closing], hm.1, hm.2.1, Or.inr hm.2.2⟩
  · exact ⟨z, false, true, by simp [closing], zx, zy, Or.inl (by simp)⟩
  · exact ⟨z, true, true, by simp [closing], zx, zy, Or.inl (by simp)⟩

private theorem at_seam {A B : Finset (ℕ × ℕ)} {x y v : ℕ}
    (meet : supp A ∩ supp B = {x,y}) (M : v ∈ supp A) (N : v ∈ supp B)
    (vx : v ≠ x) (vy : v ≠ y) : False := by
  have both := Finset.mem_inter.2 ⟨M,N⟩
  rw [meet, Finset.mem_insert, Finset.mem_singleton] at both
  exact both.elim vx vy

theorem elementary_model {S : Finset (ℕ × ℕ)} (h : Elementary S) :
    ∃ l, Shape l ∧ Copy l S := by
  obtain ⟨E,C,x,y,endp,cl,meet,rfl⟩ := h
  cases endp with
  | @diamond x y s t nodup =>
    let E : Finset (ℕ × ℕ) := {(s,x),(s,y),(x,t),(y,t),(s,t)}
    obtain ⟨z,r,l,hC,zx,zy,loc⟩ := closing_data cl (supp E)
    have fresh : z ∉ supp E := loc.elim (fun hz he => at_seam meet he hz zx zy) id
    have zs : s ≠ z := fun e => fresh (e ▸ (show s ∈ supp E by simp [E]))
    have zt : t ≠ z := fun e => fresh (e ▸ (show t ∈ supp E by simp [E]))
    have nodup' : [x,y,s,t,z].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_eq_true, and_true] at nodup ⊢
      exact ⟨⟨nodup.1.1,nodup.1.2.1,nodup.1.2.2,zx.symm⟩,
        ⟨nodup.2.1.1,nodup.2.1.2,zy.symm⟩,⟨nodup.2.2,zs⟩,zt⟩
    let g := names [x,y,s,t,z]
    refine ⟨_, .gamma r l, g, (names_injective nodup').injOn, ?_⟩
    rw [arcs_diamond, hC]
    rfl
  | @square dir D a b x y base ab xy dx dy ha hb =>
    let E := D ∪ Seven.square dir a b x y
    obtain ⟨z,r,l,hD,za,zb,zloc⟩ := closing_data base (supp E ∪ supp C)
    obtain ⟨w,t,k,hC,wx,wy,wloc⟩ := closing_data cl (insert z (supp E))
    have added : x ∈ supp E ∧ y ∈ supp E := by
      have sub : Seven.square dir a b x y ⊆ E := Finset.subset_union_right
      exact ⟨supp_mono sub (square_sites.2 (by tauto)), supp_mono sub (square_sites.2 (by tauto))⟩
    have old : supp D ⊆ supp E := supp_mono Finset.subset_union_left
    have wE : w ∉ supp E :=
      wloc.elim (fun hw hm => at_seam meet hm hw wx wy)
        (fun outside hm => outside (Finset.mem_insert_of_mem hm))
    have zx : x ≠ z := by
      intro eq
      exact zloc.elim (fun h => dx (eq ▸ h)) (fun h => h (Finset.mem_union_left _ (eq ▸ added.1)))
    have zy : y ≠ z := by
      intro eq
      exact zloc.elim (fun h => dy (eq ▸ h)) (fun h => h (Finset.mem_union_left _ (eq ▸ added.2)))
    have zw : z ≠ w := by
      intro eq
      rcases zloc with h | h
      · exact wE (eq ▸ old h)
      · rcases wloc with h' | h'
        · exact h (Finset.mem_union_right _ (eq ▸ h'))
        · exact h' (by simp [eq])
    have pairwise : [a,b,x,y,z,w].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, not_false_eq_true, and_true]
      exact ⟨⟨ab,fun e => dx (e ▸ ha),fun e => dy (e ▸ ha), za.symm,fun e => wE (e ▸ old ha)⟩,
        ⟨fun e => dx (e ▸ hb),fun e => dy (e ▸ hb),zb.symm,fun e => wE (e ▸ old hb)⟩,
        ⟨xy,zx,wx.symm⟩,⟨zy,wy.symm⟩,zw⟩
    let g := names [a,b,x,y,z,w]
    refine ⟨_, .square (!dir) r l t k, g, (names_injective pairwise).injOn, ?_⟩
    rw [arcs_four]
    change D ∪ Seven.square dir a b x y ∪ C =
      Seven.square dir a b x y ∪ (closing a b z r l).toFinset ∪ (closing x y w t k).toFinset
    rw [← hD, ← hC, Finset.union_comm D]

private theorem swapped_support (l : List Edge) :
    supp (l.map Prod.swap).toFinset = supp l.toFinset := by
  rw [← supp_rev (A := l.toFinset)]
  congr 1
  ext e
  simp [rev]

/-- A long obstruction has disjoint robust ends. Every other obstruction is
an injectively labelled member of the two elementary or four sporadic templates. -/
theorem obstruction_models {S : Finset (ℕ × ℕ)} (h : Obstruction S) :
    TwoPieces S ∨ ∃ l, Shape l ∧ Copy l S := by
  cases h with
  | chain a b cut => exact (chain_decomposition a b cut).elim (fun e => Or.inr (elementary_model e)) Or.inl
  | sporadic l hl g hg => exact Or.inr ⟨l,.spor l hl,g,hg,rfl⟩
  | sporadicRev l hl g hg => exact Or.inr ⟨_,.reversed l hl,g,by rwa [swapped_support],rfl⟩

end ChainEnds
end Seven
