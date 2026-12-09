module

public import Draft.Core.TipForms

@[expose] public section

/-!
# Forcing halves as chains grown from a single end piece

An equality half is one closed end, followed by zero or more
alternating squares. An inequality half is a closing arc or path,
or an equality half followed by the two oppositely directed joining arcs.
A terminal swap records an exchange of the two terminal names.
-/

namespace Seven.ChainEnds

theorem EndPiece.swap {E : Finset (ℕ × ℕ)} {x y : ℕ} (piece : EndPiece E x y) : EndPiece E y x := by
  cases piece with
  | @diamond x y a b distinct =>
    have perm : [y,x,a,b].Perm [x,y,a,b] := List.Perm.swap x y [a,b]
    have names := perm.nodup_iff.2 distinct
    convert EndPiece.diamond names using 1
    ext e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  | @square s C a b x y cl ab xy hx hy ha hb =>
    have reversed := EndPiece.square s cl ab xy.symm hy hx ha hb
    have eq : Seven.square s a b y x = Seven.square s a b x y := by
      ext e
      cases s <;> simp [Seven.square] <;> tauto
    rwa [eq] at reversed

end Seven.ChainEnds

namespace Seven.SquareChain
open ChainEnds

inductive Arm : Finset (ℕ × ℕ) → ℕ → ℕ → Prop
  | cap {A a b} (endPiece : EndPiece A a b) : Arm A a b
  | add {A a b} (old : Arm A a b) (r s : Bool) {u v x y}
      (free : ∀ w ∈ [u,v,x,y], w ∉ supp A) (distinct : [u,v,x,y].Nodup) :
      Arm (A ∪ links r a b u v ∪ Seven.square s u v x y) x y
  | swap {A a b} (old : Arm A a b) : Arm A b a

def Tailed (A : Finset (ℕ × ℕ)) (x y : ℕ) : Prop :=
  Closing A x y ∨ ∃ H a b s, Arm H a b ∧ x ∉ supp H ∧ y ∉ supp H ∧ x ≠ y ∧ A=H ∪ links s a b x y

theorem Tailed.swap {A x y} (h : Tailed A x y) : Tailed A y x := by
  rcases h with close | ⟨H,a,b,s,arm,hx,hy,xy,eq⟩
  · exact Or.inl close.swap
  · have exchange : links (!s) b a y x = links s a b x y := by cases s <;> simp [links,Finset.pair_comm]
    exact Or.inr ⟨H,b,a,!s,arm.swap,hy,hx,xy.symm,by rwa [exchange]⟩

theorem half_shape {A x y k} (force : Forces k A x y) :
    (k=true → Arm A x y) ∧ (k=false → Tailed A x y) := by
  induction force with
  | alpha d => exact ⟨fun h => (Bool.false_ne_true h).elim,fun _ => Or.inl (Or.inl rfl)⟩
  | @beta a b z distinct =>
    have za : z ≠ a := by rintro rfl; simp at distinct
    have zb : z ≠ b := by rintro rfl; simp at distinct
    exact ⟨fun h => (Bool.false_ne_true h).elim,
      fun _ => Or.inl (Or.inr (Or.inr ⟨z,za,zb,Or.inl rfl⟩))⟩
  | gamma d => exact ⟨fun _ => .cap (.diamond d),fun h => (Bool.false_ne_true h.symm).elim⟩
  | @square s A a b x y f hx hy xy ih =>
    refine ⟨fun _ => ?_,fun h => (Bool.false_ne_true h.symm).elim⟩
    rcases ih.2 rfl with close | ⟨H,p,q,r,old,ha,hb,ab,shape⟩
    · exact .cap (.square s close f.ne xy hx hy f.left_mem f.right_mem)
    · have sub : H ⊆ A := shape ▸ Finset.subset_union_left
      have fresh : ∀ w ∈ [a,b,x,y], w ∉ supp H := by
        intro w hw
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact fun e => hx (supp_mono sub e)
        · exact fun e => hy (supp_mono sub e)
      have ax : a ≠ x := fun eq => hx (eq ▸ f.left_mem)
      have bx : b ≠ x := fun eq => hx (eq ▸ f.right_mem)
      have ay : a ≠ y := fun eq => hy (eq ▸ f.left_mem)
      have by' : b ≠ y := fun eq => hy (eq ▸ f.right_mem)
      have nodup : [a,b,x,y].Nodup := by simp [List.nodup_cons,ab,ax,ay,bx,by',xy]
      rw [shape]
      exact old.add r s fresh nodup
  | @join A a b x y f hx hy xy ih =>
    exact ⟨fun h => (Bool.false_ne_true h).elim,fun _ => Or.inr ⟨A,a,b,true,ih.1 rfl,hx,hy,xy,rfl⟩⟩
  | swap f ih => exact ⟨fun h => (ih.1 h).swap,fun h => (ih.2 h).swap⟩

theorem Arm.sites {A x y} (h : Arm A x y) : x ∈ supp A ∧ y ∈ supp A := by
  induction h with
  | cap piece =>
    cases piece with
    | diamond names => simp
    | square s close ab xy hx hy ha hb =>
      simp only [supp_union,Finset.mem_union,ChainEnds.square_sites]
      tauto
  | add arm r s free distinct ih =>
    simp only [supp_union,Finset.mem_union,ChainEnds.square_sites]
    tauto
  | swap arm ih => exact ih.symm

/-- The original end is either the entire arm or disjoint from both
of its current terminal vertices. -/
theorem Arm.remote {A x y} (h : Arm A x y) : ∃ E ⊆ A, (∃ a b, EndPiece E a b) ∧
    (EndPiece A x y ∨ x ∉ supp E ∧ y ∉ supp E) := by
  induction h with
  | cap endPiece => exact ⟨_,Finset.Subset.rfl,⟨_,_,endPiece⟩,Or.inl endPiece⟩
  | @add A a b arm r s u v x y free distinct ih =>
    obtain ⟨E,sub,piece,_⟩ := ih
    exact ⟨E,sub.trans (Finset.subset_union_left.trans Finset.subset_union_left),piece,Or.inr
      ⟨fun e => free x (by simp) (supp_mono sub e),fun e => free y (by simp) (supp_mono sub e)⟩⟩
  | swap arm ih =>
    obtain ⟨E,sub,piece,sites⟩ := ih
    exact ⟨E,sub,piece,sites.imp EndPiece.swap And.symm⟩

end Seven.SquareChain
