module

public import Draft.Core.ClosedArms
public import Draft.Core.OneArcFourPole

@[expose] public section

/-!
# The last square and the common neighbours at a free pair

Every equality arm ends in a cap or an explicit last square. Its free
pair has two common neighbours, including in a diamond. After any one
arc is erased, at least one common neighbour remains.
-/

namespace Seven.SquareChain
open ChainEnds

def Last (A : Finset (ℕ × ℕ)) (x y : ℕ) : Prop :=
  ∃ H a b r s u v, Arm H a b ∧
    (∀ z ∈ [u,v,x,y], z ∉ supp H) ∧ [u,v,x,y].Nodup ∧
    A=H ∪ links r a b u v ∪ Seven.square s u v x y

theorem Last.swap {A x y} (h : Last A x y) : Last A y x := by
  obtain ⟨H,a,b,r,s,u,v,old,free,names,eq⟩ := h
  have switch : Seven.square s u v y x = Seven.square s u v x y := by
    ext d
    cases s <;> simp [Seven.square] <;> tauto
  have perm : [u,v,y,x].Perm [u,v,x,y] := (List.Perm.swap x y []).cons v |>.cons u
  exact ⟨H,a,b,r,s,u,v,old,fun z hz => free z (perm.mem_iff.1 hz),perm.nodup_iff.2 names,by rwa [switch]⟩

theorem Arm.last {A x y} (h : Arm A x y) : EndPiece A x y ∨ Last A x y := by
  induction h with
  | cap e => exact Or.inl e
  | @add H a b arm r s u v x y free names _ => exact Or.inr ⟨H,a,b,r,s,u,v,arm,free,names,rfl⟩
  | swap arm ih => exact ih.imp EndPiece.swap Last.swap

private def Twins (A : Finset (ℕ × ℕ)) (x y : ℕ) : Prop :=
  ∃ u v, [x,y,u,v].Nodup ∧ Nb A x u ∧ Nb A x v ∧ Nb A y u ∧ Nb A y v

private theorem of_square {A : Finset (ℕ × ℕ)} {u v x y} (r : Bool)
    (names : [u,v,x,y].Nodup) (inc : Seven.square r u v x y ⊆ A) : Twins A x y := by
  have old : [x,y,u,v].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      and_true,List.nodup_nil,not_or] at names ⊢
    grind
  obtain ⟨ux,uy,vx,vy⟩ := square_nbs r u v x y
  exact ⟨u,v,old,ux.symm.mono inc,vx.symm.mono inc,uy.symm.mono inc,vy.symm.mono inc⟩

private theorem Arm.twins {A x y} (h : Arm A x y) : Twins A x y := by
  rcases h.last with cap | ⟨H,a,b,r,s,u,v,old,free,names,eq⟩
  · cases cap with
    | @diamond x y u v names => exact ⟨u,v,names,by simp,by simp,by simp,by simp⟩
    | @square s C u v x y cl uv xy fx fy hu hv =>
      have names : [u,v,x,y].Nodup := by
        simp [List.nodup_cons,uv,xy]
        grind
      exact of_square s names Finset.subset_union_right
  · exact of_square s names (eq ▸ Finset.subset_union_right)

theorem Arm.common_erase {A x y} (h : Arm A x y) (e : ℕ × ℕ) :
    ∃ z, Nb (A.erase e) x z ∧ Nb (A.erase e) y z := by
  obtain ⟨u,v,distinct,xu,xv,yu,yv⟩ := h.twins
  have ne : (x ≠ y ∧ x ≠ u ∧ x ≠ v) ∧ (y ≠ u ∧ y ≠ v) ∧ u ≠ v := by
    simpa [List.nodup_cons,not_or] using distinct
  by_cases keep : Nb (A.erase e) x u ∧ Nb (A.erase e) y u
  · exact ⟨u,keep⟩
  · refine ⟨v,?_⟩
    simp only [Nb,Finset.mem_erase] at keep xu xv yu yv ⊢
    grind

theorem Arm.marked {A x y G X} {e f : ℕ × ℕ} (h : Arm A x y) (cubic : C4C G)
    (sub : X ⊆ supp G) (large : 2 ≤ X.card) (old : supp A ⊆ supp G \ X)
    (inc : A ⊆ del G X ∪ {e,f}) : e ∈ A ∨ f ∈ A := by
  by_contra! absent
  obtain ⟨E,part,⟨a,b,cap⟩,_⟩ := h.remote
  have orig : E ⊆ G := by
    intro d hd
    rcases Finset.mem_union.1 (inc (part hd)) with given | req
    · exact del_subset given
    · simp only [Finset.mem_insert,Finset.mem_singleton] at req
      rcases req with rfl | rfl
      · exact (absent.1 (part hd)).elim
      · exact (absent.2 (part hd)).elim
  have counts := cap.density
  have bound := cubic.exterior_density sub large ((supp_mono part).trans old) counts.1 orig Finset.Subset.rfl
  omega

end Seven.SquareChain
