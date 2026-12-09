module

public import Draft.Core.PairedArms
public import Draft.Core.OneArcFourPole
public import Draft.Core.FourPoleCompletion

@[expose] public section

/-!
# Adjacent end caps leave no intervening square

When an obstruction has two disjoint end pieces, either they form the
whole graph with the two joining arcs or they can be chosen with no edge
between them. In a tree replacement every end piece contains a centre.
Thus the second alternative can occur only when the edge between the
centres is absent from the obstruction.
-/

namespace Seven.SquareChain
open ChainEnds

def ShortPair (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ L R a b x y r, EndPiece L a b ∧ EndPiece R x y ∧ Disjoint (supp L) (supp R) ∧
    S=L ∪ R ∪ links r a b x y

def FarPair (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ E ⊆ S, ∃ F ⊆ S, Disjoint (supp E) (supp F) ∧ (∃ a b, EndPiece E a b) ∧
    (∃ x y, EndPiece F x y) ∧ ∀ u ∈ supp E, ∀ v ∈ supp F, ¬ Nb S u v

theorem Paired.separate {S : Finset (ℕ × ℕ)} (pair : Paired S) : ShortPair S ∨ FarPair S := by
  obtain ⟨L,R,a,b,x,y,r,left,right,dis,rfl⟩ := pair
  obtain ⟨E,hE,capE,ea⟩ := left.remote
  obtain ⟨F,hF,capF,fb⟩ := right.remote
  have sep := dis.mono (supp_mono hE) (supp_mono hF)
  by_cases small : EndPiece L a b ∧ EndPiece R x y
  · exact Or.inl ⟨L,R,a,b,x,y,r,small.1,small.2,dis,rfl⟩
  · refine Or.inr ⟨E,hE.trans (Finset.subset_union_left.trans Finset.subset_union_left),
      F,hF.trans (Finset.subset_union_right.trans Finset.subset_union_left),sep,capE,capF,?_⟩
    intro u hu v hv adj
    have uL := supp_mono hE hu
    have vR := supp_mono hF hv
    have uR : u ∉ supp R := Finset.disjoint_left.1 dis uL
    have vL : v ∉ supp L := Finset.disjoint_right.1 dis vR
    have edge : Nb (links r a b x y) u v := by
      rw [nb_union,nb_union] at adj
      exact adj.resolve_left (fun k => k.elim (fun l => vL l.right_mem) (fun m => uR m.left_mem))
    have eu := (links_sites r a b x y u).1 edge.left_mem
    have ev := (links_sites r a b x y v).1 edge.right_mem
    have uX : u≠x := by rintro rfl; exact uR right.sites.1
    have uY : u≠y := by rintro rfl; exact uR right.sites.2
    have vA : v≠a := by rintro rfl; exact vL left.sites.1
    have vB : v≠b := by rintro rfl; exact vL left.sites.2
    apply small
    constructor
    · refine ea.resolve_right fun rem => ?_
      rcases eu with rfl | rfl | h | h
      · exact rem.1 hu
      · exact rem.2 hu
      · exact uX h
      · exact uY h
    · refine fb.resolve_right fun rem => ?_
      rcases ev with h | h | rfl | rfl
      · exact vA h
      · exact vB h
      · exact rem.1 hv
      · exact rem.2 hv

variable {G J S E : Finset (ℕ × ℕ)} {X : Finset ℕ} {z w a b : ℕ}

theorem end_meets_centres (m : EdgeClosure G J (supp G \ X) z w) (h : C4C G) (sub : X ⊆ supp G)
    (large : 2 ≤ X.card) (inc : E ⊆ J) (endPiece : EndPiece E a b) :
    z ∈ supp E ∨ w ∈ supp E := by
  by_contra! away
  have old : supp E ⊆ supp G \ X := by
    intro v hv
    have slots := supp_mono inc hv
    rw [m.support,Finset.mem_insert,Finset.mem_insert] at slots
    rcases slots with rfl | rfl | old
    · exact (away.1 hv).elim
    · exact (away.2 hv).elim
    · exact old
  have arcs : E ⊆ G := by
    intro e he
    have internal : e ∈ inside J (supp G \ X) := mem_inside.2 ⟨inc he,old (fst_mem_supp he),old (snd_mem_supp he)⟩
    rw [m.old_arcs] at internal
    exact inside_subset internal
  have counts := endPiece.density
  have lower := h.exterior_density sub large old counts.1 arcs Finset.Subset.rfl
  omega

theorem FarPair.no_centre_edge (pair : FarPair S) (m : EdgeClosure G J (supp G \ X) z w)
    (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card) (inc : S ⊆ J) : ¬ Nb S z w := by
  obtain ⟨A,hA,B,hB,dis,⟨_,_,ea⟩,⟨_,_,eb⟩,far⟩ := pair
  rcases end_meets_centres m h sub large (hA.trans inc) ea with az | aw <;>
    rcases end_meets_centres m h sub large (hB.trans inc) eb with bz | bw
  · exact (Finset.disjoint_left.1 dis az bz).elim
  · exact far z az w bw
  · exact fun edge => far w aw z bz edge.symm
  · exact (Finset.disjoint_left.1 dis aw bw).elim

end Seven.SquareChain
