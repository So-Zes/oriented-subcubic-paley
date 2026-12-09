module

public import Draft.Core.CapPlacement

@[expose] public section

/-! # The two free beta tips at the boundary of a joined cap pair

The joins fill the two free ports of both caps. An extra arc on this
support can therefore only connect two beta tips; it fills the last
incidence of both tips.
-/

namespace Seven.SquareChain

open Finset

structure CapJoin (S : ArcPin.ArcSet) where
  L : ArcPin.ArcSet
  R : ArcPin.ArcSet
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  dir : Bool
  left : CapPlacement L a b
  right : CapPlacement R x y
  disjoint : Disjoint (supp L) (supp R)
  edges : S=L ∪ R ∪ links dir a b x y

namespace CapJoin

variable {S C : ArcPin.ArcSet} (J : CapJoin S)

abbrev seams := links J.dir J.a J.b J.x J.y

theorem left_sub : J.L ⊆ S :=
  (show J.L ⊆ J.L ∪ J.R ∪ J.seams from subset_union_left.trans subset_union_left).trans J.edges.ge
theorem right_sub : J.R ⊆ S :=
  (show J.R ⊆ J.L ∪ J.R ∪ J.seams from subset_union_right.trans subset_union_left).trans J.edges.ge
theorem seams_sub : J.seams ⊆ S :=
  (show J.seams ⊆ J.L ∪ J.R ∪ J.seams from subset_union_right).trans J.edges.ge

theorem incidences : Nb S J.a J.x ∧ Nb S J.b J.y := by
  have h : Nb J.seams J.a J.x ∧ Nb J.seams J.b J.y := by
    unfold seams links
    cases J.dir <;> simp [Nb]
  exact ⟨h.1.mono J.seams_sub,h.2.mono J.seams_sub⟩

theorem attached (sub : S ⊆ C) : Attached C J.L J.a J.b ∧ Attached C J.R J.x J.y := by
  obtain ⟨l,r⟩ := J.incidences
  obtain ⟨a,b⟩ := J.left.ports
  obtain ⟨x,y⟩ := J.right.ports
  exact ⟨⟨_,_,disjoint_right.1 J.disjoint x,disjoint_right.1 J.disjoint y,l.mono sub,r.mono sub⟩,
    ⟨_,_,disjoint_left.1 J.disjoint a,disjoint_left.1 J.disjoint b,l.symm.mono sub,r.symm.mono sub⟩⟩

theorem support : supp S=supp J.L ∪ supp J.R := by
  refine (congrArg supp J.edges).trans ?_
  rw [supp_union,supp_union]
  apply union_eq_left.2
  have l := J.left.ports
  have r := J.right.ports
  cases J.dir <;> simp only [links,Bool.false_eq_true,ite_false,ite_true,supp_insert,supp_singleton]
  all_goals
    intro v hv
    simp only [mem_union,mem_insert,mem_singleton] at hv ⊢
    rcases hv with (rfl | rfl) | (rfl | rfl) <;> tauto

include J in
theorem lower (sub : S ⊆ C) {v : ℕ} (hv : v ∈ supp S) : 2≤deg C v := by
  rw [J.support,mem_union] at hv
  exact hv.elim (J.left.lower (J.left_sub.trans sub)) (J.right.lower (J.right_sub.trans sub))

theorem thin (sub : S ⊆ C) (o : Oriented C) (d : Subcubic C) {v : ℕ} (hv : v ∈ supp S)
    (degV : deg C v≤2) : (J.left.long=true ∧ v=J.left.name 4) ∨ (J.right.long=true ∧ v=J.right.name 4) := by
  obtain ⟨atL,atR⟩ := J.attached sub
  rw [J.support,mem_union] at hv
  exact hv.imp (fun h => J.left.thin (J.left_sub.trans sub) o d atL h degV)
    (fun h => J.right.thin (J.right_sub.trans sub) o d atR h degV)

theorem close_tips {e : ℕ × ℕ} (fresh : e ∉ S) (eq : C=insert e S) (span : supp C=supp S)
    (o : Oriented C) (d : Subcubic C) :
    J.left.long=true ∧ J.right.long=true ∧
      (e=(J.left.name 4,J.right.name 4) ∨ e=(J.right.name 4,J.left.name 4)) := by
  rcases e with ⟨v,w⟩
  have here : (v,w) ∈ C := eq.ge (mem_insert_self (v,w) S)
  have ne := o.ne here
  have sub : S ⊆ C := (subset_insert (v,w) S).trans eq.ge
  have first := d v
  have last := d w
  rw [eq,deg_insert fresh] at first last
  simp only [ite_true,ne,Ne.symm ne,ite_false] at first last
  have left := J.thin (C:=S) (Subset.rfl) (o.mono sub) (d.mono sub) (span ▸ fst_mem_supp here) (by omega : deg S v≤2)
  have right := J.thin (C:=S) (Subset.rfl) (o.mono sub) (d.mono sub) (span ▸ snd_mem_supp here) (by omega : deg S w≤2)
  rcases left with ⟨l,p⟩ | ⟨r,p⟩ <;> rcases right with ⟨l',q⟩ | ⟨r',q⟩
  · exact False.elim (ne (p.trans q.symm))
  · exact ⟨l,r',Or.inl (Prod.ext p q)⟩
  · exact ⟨l',r,Or.inr (Prod.ext p q)⟩
  · exact False.elim (ne (p.trans q.symm))

include J in
theorem closed_cubic {e : ℕ × ℕ} (fresh : e ∉ S) (eq : C=insert e S) (span : supp C=supp S)
    (o : Oriented C) (d : Subcubic C) {v : ℕ} (hv : v ∈ supp C) : deg C v=3 := by
  obtain ⟨_,_,ends⟩ := J.close_tips fresh eq span o d
  have sub : S ⊆ C := (subset_insert e S).trans eq.ge
  have core : v ∈ supp S := span ▸ hv
  have room := d v
  have low := J.lower (C:=S) (Subset.rfl) core
  by_contra ne
  have tiny : deg C v≤2 := by omega
  have thin := J.thin sub o d core tiny
  rcases ends with rfl | rfl <;> rw [eq,deg_insert fresh] at tiny
  all_goals rcases thin with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [ite_true] at tiny <;> omega

end CapJoin
end Seven.SquareChain
