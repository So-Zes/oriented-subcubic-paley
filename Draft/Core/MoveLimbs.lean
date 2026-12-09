module

public import Draft.Core.MovePaths

@[expose] public section

/-! # Lifting a two-edge limb of a cap

The interior of each lifted edge is private. Concatenation at one old
site produces a simple path. Two such limbs are internally disjoint
when their middle sites and underlying shore edges are distinct.
-/

namespace Seven.MoveFamily

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}

noncomputable def vertices (o : Oriented G) (legal : Oriented F.graph) (x y : ℕ) : List ℕ := by
  classical
  exact if e : Nb F.graph x y then (Classical.choice (F.edgePath o legal e)).inner else []

theorem path_data (o : Oriented G) (legal : Oriented F.graph) {x y : ℕ} (xy : Nb F.graph x y) :
    let D := vertices o legal x y
    Theta.Path G x y D ∧ D.length≤2 ∧ ∀ w ∈ D, ∃ m ∈ F.moves,
      Endpoints m.old x y ∧ w ∈ m.arms ∧ (D.length=2 ↔ m.first≠m.last) := by
  classical
  simp only [vertices,dite_eq_left xy]
  let I := Classical.choice (F.edgePath o legal xy)
  exact ⟨I.path,I.bound,I.lifted⟩

theorem vertices_away (o : Oriented G) (legal : Oriented F.graph) {x y z : ℕ}
    (old : z ∈ supp F.graph) : z ∉ vertices o legal x y := by
  classical
  by_cases xy : Nb F.graph x y
  · rw [vertices,dite_eq_left xy]
    exact fun h => (mem_sdiff.1 (F.support old)).2 ((Classical.choice (F.edgePath o legal xy)).fresh F h)
  · simp [vertices,xy]

theorem vertices_disjoint (o : Oriented G) (legal : Oriented F.graph) {x y a b : ℕ}
    (different : ¬ Endpoints (x,y) a b) : Theta.Apart (vertices o legal x y) (vertices o legal a b) := by
  classical
  by_cases one : Nb F.graph x y
  · by_cases two : Nb F.graph a b
    · simp only [vertices,dite_eq_left one,dite_eq_left two]
      exact (Classical.choice (F.edgePath o legal one)).apart F (Classical.choice (F.edgePath o legal two)) different
    · simp [vertices,two,Theta.Apart]
  · simp [vertices,one,Theta.Apart]

def limb (leg : ℕ → ℕ → List ℕ) (x a y : ℕ) := leg x a ++ a :: leg a y

theorem two_edges (o : Oriented G) (legal : Oriented F.graph) {x a y : ℕ} (xay : [x,a,y].Nodup)
    (xa : Nb F.graph x a) (ay : Nb F.graph a y) : Theta.Path G x y (limb (vertices o legal) x a y) := by
  let v := vertices o legal
  obtain ⟨one,_,_⟩ := path_data o legal xa
  obtain ⟨two,_,_⟩ := path_data o legal ay
  have distinct : ¬ Endpoints (x,a) a y := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,not_or,and_true] at xay
    simp [Endpoints,xay.1.1,xay.1.2]
  have dis := vertices_disjoint o legal distinct
  have first : ((x::v x a)++[a]).IsChain (Nb G) := one.steps
  have second : ([a]++(v a y++[y])).IsChain (Nb G) := two.steps
  have path := first.append_overlap second (by simp)
  have np := one.simple
  have nq := two.simple
  have z₁ := vertices_away (x := x) (y := a) o legal ay.right_mem
  have z₂ := vertices_away (x := a) (y := y) o legal xa.left_mem
  have z₃ := vertices_away (x := x) (y := a) o legal xa.right_mem
  have z₄ := vertices_away (x := a) (y := y) o legal xa.right_mem
  refine ⟨?_,by simpa only [limb,List.cons_append,List.append_assoc,List.singleton_append,List.nil_append] using path⟩
  simp only [limb,List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.nodup_nil,not_false_eq_true,and_true] at np nq xay ⊢
  unfold Theta.Apart at dis
  grind

theorem limb_disjoint (o : Oriented G) (legal : Oriented F.graph) {x y a b : ℕ}
    (nd : [x,y,a,b].Nodup) (ha : a ∈ supp F.graph) (hb : b ∈ supp F.graph) :
    Theta.Apart (limb (vertices o legal) x a y) (limb (vertices o legal) x b y) := by
  have names := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,not_or,and_true] at names
  have sep (i j k l : ℕ) (apart : ¬Endpoints (i,j) k l) := vertices_disjoint o legal apart
  have aa := sep x a x b (by simp [Endpoints]; grind)
  have ab := sep x a b y (by simp [Endpoints]; grind)
  have ba := sep a y x b (by simp [Endpoints]; grind)
  have bb := sep a y b y (by simp [Endpoints]; grind)
  have ca := vertices_away (x := x) (y := b) o legal ha
  have cb := vertices_away (x := b) (y := y) o legal ha
  have da := vertices_away (x := x) (y := a) o legal hb
  have db := vertices_away (x := a) (y := y) o legal hb
  unfold Theta.Apart at aa ab ba bb ⊢
  simp only [limb,List.mem_append,List.mem_cons]
  grind

theorem direct_disjoint (o : Oriented G) (legal : Oriented F.graph) {x y a : ℕ} (nd : [x,y,a].Nodup)
    (ha : a ∈ supp F.graph) : Theta.Apart (limb (vertices o legal) x a y) (vertices o legal x y) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,not_or,and_true] at nd
  have left := vertices_disjoint o legal (x := x) (y := a) (a := x) (b := y) (by simp [Endpoints]; grind)
  have right := vertices_disjoint o legal (x := a) (y := y) (a := x) (b := y) (by simp [Endpoints]; grind)
  have notA := vertices_away (x := x) (y := y) o legal ha
  unfold Theta.Apart at left right ⊢
  simp only [limb,List.mem_append,List.mem_cons]
  grind

end Seven.MoveFamily
