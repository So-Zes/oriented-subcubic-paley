module

public import Draft.Core.MoveDegree
public import Draft.Core.ThetaPaths

@[expose] public section

/-! # Paths that replace edges of the exterior

An ordinary mark lifts to two edges, and a run mark to three. The
interior names belong to the move and avoid the entire shore graph.
Distinct unoriented edges have disjoint sets of such interior names.
-/

namespace Seven

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ}

def Endpoints (e : ℕ × ℕ) (x y : ℕ) := e=(x,y) ∨ e=(y,x)

theorem Endpoints.symm {e x y} (h : Endpoints e x y) : Endpoints e y x := h.elim Or.inr Or.inl

theorem Endpoints.common_edge {e f g : ℕ × ℕ} (first : Endpoints e f.1 f.2)
    (second : Endpoints e g.1 g.2) : Endpoints f g.1 g.2 := by
  obtain ⟨a,b⟩ := e
  obtain ⟨x,y⟩ := f
  obtain ⟨u,v⟩ := g
  simp only [Endpoints,Prod.mk.injEq] at first second ⊢
  grind only

namespace MoveFamily

variable (F : MoveFamily G K X)

/-- The selected physical path for a particular unordered shore edge. -/
structure EdgePath (x y : ℕ) where
  inner : List ℕ
  path : Theta.Path G x y inner
  bound : inner.length≤2
  lifted : ∀ w ∈ inner, ∃ m ∈ F.moves, Endpoints m.old x y ∧ w ∈ m.arms ∧
    (inner.length=2 ↔ m.first≠m.last)

theorem EdgePath.fresh {x y : ℕ} (D : F.EdgePath x y) {w} (hw : w ∈ D.inner) : w ∈ X := by
  obtain ⟨m,hm,_,arm,_⟩ := D.lifted w hw
  exact (F.valid m hm).removed arm

theorem EdgePath.apart {x y u v : ℕ} (D : F.EdgePath x y) (T : F.EdgePath u v)
    (different : ¬ Endpoints (x,y) u v) : Theta.Apart D.inner T.inner := by
  intro w hw hw'
  obtain ⟨m,hm,xy,arm,_⟩ := D.lifted w hw
  obtain ⟨t,ht,uv,arm',_⟩ := T.lifted w hw'
  have key := F.private_arms m hm t ht w arm arm'
  apply different
  unfold Endpoints at xy uv ⊢
  grind

theorem EdgePath.reverse {x y : ℕ} (D : F.EdgePath x y) : Nonempty (F.EdgePath y x) := by
  have r := List.isChain_reverse.2 (D.path.steps.imp fun _ _ h => h.symm)
  have order : (x :: (D.inner ++ [y])).reverse = y :: (D.inner.reverse ++ [x]) := by simp
  refine ⟨D.inner.reverse,⟨order ▸ List.nodup_reverse.2 D.path.simple,by simpa using r⟩,by simpa using D.bound,?_⟩
  intro w hw
  obtain ⟨m,hm,edge,arm,len⟩ := D.lifted w (List.mem_reverse.1 hw)
  exact ⟨m,hm,edge.symm,arm,by simpa using len⟩

private theorem path_of_move {m : LegMove} (hm : m ∈ F.moves) (o : Oriented G) :
    Nonempty (F.EdgePath m.left m.right) := by
  have M := F.valid m hm
  have lf : m.left ≠ m.first := fun eq => M.leftOut (eq.symm ▸ M.firstIn)
  have ll : m.left ≠ m.last := fun eq => M.leftOut (eq.symm ▸ M.lastIn)
  have rf : m.first ≠ m.right := fun eq => M.rightOut (eq ▸ M.firstIn)
  have rl : m.last ≠ m.right := fun eq => M.rightOut (eq ▸ M.lastIn)
  rcases M.shape with ⟨same,_,_,_,_⟩ | ⟨run,_,_⟩
  · refine ⟨[m.first],⟨by simp [lf,m.apart,rf],?_⟩,by simp,?_⟩
    · simpa only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true] using
        And.intro (Nb.of_mem M.incoming) (same.symm ▸ Nb.of_mem M.outgoing)
    · intro w hw
      obtain rfl := List.mem_singleton.1 hw
      exact ⟨m,hm,Or.inr rfl,mem_insert_self ..,by simp [same]⟩
  · have diff := o.ne run.middle
    refine ⟨[m.first,m.last],⟨by simp [lf,ll,m.apart,rf,rl,diff],?_⟩,by simp,?_⟩
    · simpa only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true] using
        And.intro (Nb.of_mem M.incoming) (And.intro (Nb.of_mem run.middle) (Nb.of_mem M.outgoing))
    · intro w hw
      exact ⟨m,hm,Or.inr rfl,by simpa [LegMove.arms] using hw,by simp [diff]⟩

theorem edgePath (o : Oriented G) (legal : Oriented F.graph) {x y : ℕ} (edge : Nb F.graph x y) :
    Nonempty (F.EdgePath x y) := by
  classical
  have directed {a b : ℕ} (arc : (a,b) ∈ F.graph) : Nonempty (F.EdgePath a b) := by
    by_cases old : (a,b) ∈ del G X
    · exact ⟨[],⟨by simp [legal.ne arc],List.isChain_pair.2 (Nb.of_mem (del_subset old))⟩,by decide,by simp⟩
    · obtain ⟨m,hm,eq⟩ := mem_image.1 ((mem_union.1 arc).resolve_left old)
      obtain ⟨left,right⟩ := Prod.mk.inj eq
      obtain ⟨D⟩ := path_of_move F hm o
      exact left ▸ right ▸ D.reverse F
  rcases edge with arc | arc
  · exact directed arc
  · obtain ⟨D⟩ := directed arc
    exact D.reverse F

end MoveFamily
end Seven
