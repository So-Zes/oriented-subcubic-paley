module

public import Draft.Core.ClosedArms
public import Draft.Core.SmallModels

@[expose] public section

/-!
# The two connected arms of a closed obstruction

Closing a final square turns it into the end piece of the second arm.
If the inequality half already ends in a join, its old equality half
is the first arm. In either case the two supports are disjoint.
-/

namespace Seven.SquareChain
open ChainEnds

def Paired (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ L R a b x y r, Arm L a b ∧ Arm R x y ∧ Disjoint (supp L) (supp R) ∧
    S=L ∪ R ∪ links r a b x y

private theorem ends {C : Finset (ℕ × ℕ)} {x y : ℕ} (h : Closing C x y) : x ∈ supp C ∧ y ∈ supp C := by
  rcases h with rfl | rfl | ⟨z,_,_,rfl | rfl⟩ <;> simp

private theorem turn (s : Bool) (u v x y : ℕ) :
    Seven.square (!s) x y u v = Seven.square s u v x y := by
  ext ⟨a,b⟩
  cases s <;> simp [Seven.square] <;> tauto

private theorem avoid {C B : Finset (ℕ × ℕ)} {x y z : ℕ} (cut : supp C ∩ supp B = {x,y})
    (hz : z ∈ supp B) (zx : z ≠ x) (zy : z ≠ y) : z ∉ supp C := by
  intro old
  have both := Finset.mem_inter.2 ⟨old,hz⟩
  rw [cut,Finset.mem_insert,Finset.mem_singleton] at both
  exact both.elim zx zy

theorem Arm.close {B x y} (arm : Arm B x y) : ∀ C, Closing C x y → supp C ∩ supp B = {x,y} →
    Elementary (C∪B) ∨ Paired (C∪B) := by
  induction arm with
  | cap e =>
    intro C close cut
    exact Or.inl ⟨_,C,_,_,e,close,by rwa [Finset.inter_comm],Finset.union_comm ..⟩
  | swap arm ih =>
    intro C close cut
    exact ih C close.swap (cut.trans (Finset.pair_comm ..))
  | @add L a b arm r s u v x y free distinct ih =>
    intro C close cut
    let R := C ∪ Seven.square (!s) x y u v
    have uv : u ≠ v := by rintro rfl; simp at distinct
    have xy : x ≠ y := by rintro rfl; simp at distinct
    have freshC (z) (mem : z ∈ [u,v,x,y]) (zx : z ≠ x) (zy : z ≠ y) : z ∉ supp C := by
      apply avoid cut _ zx zy
      apply supp_mono Finset.subset_union_right
      rw [ChainEnds.square_sites]
      simpa using mem
    have uC := freshC u (by simp) (by rintro rfl; simp at distinct) (by rintro rfl; simp at distinct)
    have vC := freshC v (by simp) (by rintro rfl; simp at distinct) (by rintro rfl; simp at distinct)
    have cap : EndPiece R u v := .square (!s) close xy uv uC vC (ends close).1 (ends close).2
    have dis : Disjoint (supp L) (supp R) := by
      refine Finset.disjoint_left.2 fun z hz overlap => ?_
      change z ∈ supp (C ∪ Seven.square (!s) x y u v) at overlap
      rw [supp_union,Finset.mem_union,ChainEnds.square_sites] at overlap
      rcases overlap with old | rfl | rfl | rfl | rfl
      · have inc : L ⊆ L ∪ links r a b u v ∪ Seven.square s u v x y :=
          Finset.subset_union_left.trans Finset.subset_union_left
        exact avoid cut (supp_mono inc hz) (fun eq => free x (by simp) (eq ▸ hz))
          (fun eq => free y (by simp) (eq ▸ hz)) old
      · exact free _ (by simp) hz
      · exact free _ (by simp) hz
      · exact free _ (by simp) hz
      · exact free _ (by simp) hz
    refine Or.inr ⟨L,R,a,b,u,v,r,arm,.cap cap,dis,?_⟩
    unfold R
    rw [turn]
    ac_rfl

theorem paired_of_chain {A B : Finset (ℕ × ℕ)} {x y : ℕ}
    (one : Forces false A x y) (two : Forces true B x y) (cut : supp A ∩ supp B = {x,y}) :
    Elementary (A∪B) ∨ Paired (A∪B) := by
  have right := (half_shape two).1 rfl
  rcases (half_shape one).2 rfl with close | ⟨L,a,b,r,left,hx,hy,_,shape⟩
  · exact right.close A close cut
  · have inc : L ⊆ A := shape ▸ Finset.subset_union_left
    have dis : Disjoint (supp L) (supp B) := by
      refine Finset.disjoint_left.2 fun z hz hb => ?_
      have both := Finset.mem_inter.2 ⟨supp_mono inc hz,hb⟩
      rw [cut,Finset.mem_insert,Finset.mem_singleton] at both
      exact both.elim (fun eq => hx (eq ▸ hz)) (fun eq => hy (eq ▸ hz))
    exact Or.inr ⟨L,B,a,b,x,y,r,left,right,dis,by rw [shape]; ac_rfl⟩

theorem obstruction_parts {S : Finset (ℕ × ℕ)} (bad : Obstruction S) :
    (∃ l, PairTable.Shape l ∧ PairTable.Copy l S) ∨ Paired S := by
  cases bad with
  | chain f g cut =>
    rcases paired_of_chain f g cut with easy | long
    · exact Or.inl (elementary_model easy)
    · exact Or.inr long
  | sporadic l h g inj => exact Or.inl ⟨l,.spor l h,g,inj,rfl⟩
  | sporadicRev l h g inj =>
    refine Or.inl ⟨l.map Prod.swap,.reversed l h,g,?_,rfl⟩
    have support : supp (l.map Prod.swap).toFinset = supp l.toFinset := by
      rw [← supp_rev (A := l.toFinset)]
      congr 1
      ext e
      simp [rev]
    rwa [support]

end Seven.SquareChain
