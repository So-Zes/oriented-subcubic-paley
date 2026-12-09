module

public import Draft.Core.SeparatedCaps

@[expose] public section

/-! # The two exposed caps of a chain and one intervening square

Pass the external joining neighbours down the two arms of the chain.
Whenever an arm grows by one square, all four of that square's vertices
have an actual neighbour outside it. The remote cap is disjoint from the
new square and from the opposite arm.
-/

namespace Seven.SquareChain

open ChainEnds Finset

variable {A H : Finset (ℕ × ℕ)} {a b : ℕ}

def Attached (H A : Finset (ℕ × ℕ)) (a b : ℕ) :=
  ∃ p q, p ∉ supp A ∧ q ∉ supp A ∧ Nb H a p ∧ Nb H b q

theorem Attached.swap (t : Attached H A a b) : Attached H A b a := by
  obtain ⟨p,q,a,b,first,last⟩ := t
  exact ⟨q,p,b,a,last,first⟩

def OpenCap (H E : Finset (ℕ × ℕ)) := ∃ p q, EndPiece E p q ∧ Attached H E p q

def OpenSquare (H Q : Finset (ℕ × ℕ)) :=
  ∃ s a b x y, Q=Seven.square s a b x y ∧ [a,b,x,y].Nodup ∧
    ∀ u ∈ supp Q, ∃ z, z ∉ supp Q ∧ Nb H u z

private theorem incidences (s : Bool) (a b u v : ℕ) :
    Nb (links s a b u v) a u ∧ Nb (links s a b u v) b v := by
  cases s <;> simp [links,Nb]

theorem Arm.cap_in {A : Finset (ℕ × ℕ)} {a b : ℕ} (arm : Arm A a b) (sub : A ⊆ H) (ends : Attached H A a b) :
    ∃ E ⊆ A, OpenCap H E ∧ (EndPiece A a b ∨ ∃ Q ⊆ A, OpenSquare H Q ∧ Disjoint (supp E) (supp Q)) := by
  induction arm with
  | cap cap => exact ⟨_,Subset.rfl,⟨_,_,cap,ends⟩,Or.inl cap⟩
  | swap arm ih =>
    obtain ⟨E,i,f,h⟩ := ih sub ends.swap
    exact ⟨E,i,f,h.imp_left EndPiece.swap⟩
  | @add A a b old r s u v x y fresh names ih =>
    let Q := Seven.square s u v x y
    have prev : A ⊆ (A ∪ links r a b u v) ∪ Q := subset_union_left.trans subset_union_left
    have join : links r a b u v ⊆ H := (subset_union_right.trans subset_union_left).trans sub
    have squareSub : Q ⊆ (A ∪ links r a b u v) ∪ Q := subset_union_right
    obtain ⟨au,bv⟩ := incidences r a b u v
    have left := au.mono join
    have right := bv.mono join
    obtain ⟨E,inc,cap,_⟩ := ih (prev.trans sub) ⟨u,v,fresh _ (by simp),fresh _ (by simp),left,right⟩
    have dis : Disjoint (supp A) (supp Q) := by
      apply disjoint_left.2
      intro z old inQ
      rcases (square_sites.1 inQ) with h | h | h | h
      all_goals exact fresh z (by simp [h]) old
    obtain ⟨p,q,alongP,alongQ,xp,yq⟩ := ends
    refine ⟨E,inc.trans prev,cap,Or.inr ⟨Q,squareSub,⟨s,u,v,x,y,rfl,names,?_⟩,
      dis.mono (supp_mono inc) Subset.rfl⟩⟩
    intro i hi
    rcases (square_sites.1 hi) with h | h | h | h
    · exact ⟨a,disjoint_left.1 dis old.sites.1,h.symm ▸ left.symm⟩
    · exact ⟨b,disjoint_left.1 dis old.sites.2,h.symm ▸ right.symm⟩
    · exact ⟨p,fun z => alongP (supp_mono squareSub z),h.symm ▸ xp⟩
    · exact ⟨q,fun z => alongQ (supp_mono squareSub z),h.symm ▸ yq⟩

/-- The central square in the long alternative is disjoint from both cap supports. -/
theorem Paired.exposed {S : Finset (ℕ × ℕ)} (data : Paired S) (sub : S ⊆ H) :
    ∃ E ⊆ S, ∃ F ⊆ S, OpenCap H E ∧ OpenCap H F ∧ Disjoint (supp E) (supp F) ∧
      (ShortPair S ∨ ∃ Q ⊆ S, OpenSquare H Q ∧ Disjoint (supp E) (supp Q) ∧ Disjoint (supp F) (supp Q)) := by
  obtain ⟨L,R,a,b,x,y,r,left,right,dis,rfl⟩ := data
  have aL : L ⊆ L ∪ R ∪ links r a b x y := subset_union_left.trans subset_union_left
  have aR : R ⊆ L ∪ R ∪ links r a b x y := subset_union_right.trans subset_union_left
  have joint : links r a b x y ⊆ H := subset_union_right.trans sub
  obtain ⟨ax,by'⟩ := incidences r a b x y
  have con₁ := ax.mono joint
  have con₂ := by'.mono joint
  obtain ⟨E,eL,capE,caseE⟩ := left.cap_in (aL.trans sub)
    ⟨x,y,disjoint_right.1 dis right.sites.1,disjoint_right.1 dis right.sites.2,con₁,con₂⟩
  obtain ⟨F,fR,capF,caseF⟩ := right.cap_in (aR.trans sub)
    ⟨a,b,disjoint_left.1 dis left.sites.1,disjoint_left.1 dis left.sites.2,con₁.symm,con₂.symm⟩
  refine ⟨E,eL.trans aL,F,fR.trans aR,capE,capF,dis.mono (supp_mono eL) (supp_mono fR),?_⟩
  rcases caseE with one | ⟨Q,qL,openQ,away⟩
  · rcases caseF with two | ⟨Q,qR,openQ,away⟩
    · exact Or.inl ⟨L,R,a,b,x,y,r,one,two,dis,rfl⟩
    · exact Or.inr ⟨Q,qR.trans aR,openQ,dis.mono (supp_mono eL) (supp_mono qR),away⟩
  · exact Or.inr ⟨Q,qL.trans aL,openQ,away,dis.symm.mono (supp_mono fR) (supp_mono qL)⟩

end Seven.SquareChain
