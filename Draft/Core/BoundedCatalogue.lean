module

public import Draft.Core.BoundedGraphList
public import Draft.Core.SmallTemplate

@[expose] public section

/-!
# The full cubic completions and the excluded dense subdrawings

A valid completion of a template is one of the 148 directed graphs in
the catalogue. The 34 excluded subdrawings violate the exterior density
bound individually.
-/

namespace Seven.Bounded
open PairTable

private def full (A : Finset E) : Prop := Oriented A ∧ ∀ v ∈ supp A, deg A v=3

private instance (A : Finset E) : Decidable (full A) := by unfold full Oriented; infer_instance

private def deficient (A : Finset E) : List V :=
  (List.finRange 10).filter fun v => deg A v=2

private def covered (A : Finset E) : Prop :=
  (full A → code A ∈ models) ∧
  ((deficient A).all fun u => (deficient A).all fun v =>
    decide (full (insert (u,v) A) → code (insert (u,v) A) ∈ models))=true

private theorem read_pair {A : Finset E} (h : covered A) {u v : V}
    (a : deg A u=2) (b : deg A v=2) :
    full (insert (u,v) A) → code (insert (u,v) A) ∈ models := by
  have x : u ∈ deficient A := by simp [deficient,a]
  have y : v ∈ deficient A := by simp [deficient,b]
  exact of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h.2 u x) v y)

private instance (A : Finset E) : Decidable (covered A) := by unfold covered; infer_instance

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem gamma : ∀ r l, covered (ren (Fin.castAdd 2) (diamond r l).toFinset) := by decide +kernel

private theorem sq0 : ∀ r l t k, covered (ren (Fin.castAdd 2) (four false r l t k).toFinset) := by decide +kernel

private theorem sq1 : ∀ r l t k, covered (ren (Fin.castAdd 2) (four true r l t k).toFinset) := by decide +kernel

private theorem extra : (sporadic.all fun l => decide (covered (ren (Fin.castAdd 2) l.toFinset) ∧
    covered (ren (Fin.castAdd 2) (l.map Prod.swap).toFinset)))=true := by decide +kernel

private def caps : List Cap := [.diamond,.square false false false,.square false false true,
  .square false true false,.square false true true,.square true false false,.square true false true,
  .square true true false,.square true true true]

private theorem present (c : Cap) : c ∈ caps := by
  cases c with
  | diamond => decide +kernel
  | square s r l => cases s <;> cases r <;> cases l <;> decide +kernel

private def against (c : Cap) : Bool := caps.all fun d => decide (∀ r, covered (joined c d r))

private theorem row0 : against (.diamond)=true := by decide +kernel
private theorem row1 : against (.square false false false)=true := by decide +kernel
private theorem row2 : against (.square false false true)=true := by decide +kernel
private theorem row3 : against (.square false true false)=true := by decide +kernel
private theorem row4 : against (.square false true true)=true := by decide +kernel
private theorem row5 : against (.square true false false)=true := by decide +kernel
private theorem row6 : against (.square true false true)=true := by decide +kernel
private theorem row7 : against (.square true true false)=true := by decide +kernel
private theorem row8 : against (.square true true true)=true := by decide +kernel

private theorem allCaps : (caps.all against)=true := by
  simp only [caps,List.all_cons,List.all_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,Bool.true_and]

private theorem on_template {A : Finset E} (shape : Template A) : covered A := by
  cases shape with
  | one h =>
    cases h with
    | gamma r k => exact gamma r k
    | square s r l t k => cases s <;> first | exact sq0 r l t k | exact sq1 r l t k
    | spor l mem => exact (of_decide_eq_true (List.all_eq_true.1 extra _ mem)).1
    | reversed l mem => exact (of_decide_eq_true (List.all_eq_true.1 extra _ mem)).2
  | two a b r =>
    have row := List.all_eq_true.1 allCaps a (present a)
    exact (of_decide_eq_true (List.all_eq_true.1 row b (present b))) r

theorem Complete.listed {M : Finset E} (comp : Complete M) : ∃ m ∈ models, M=graph m := by
  obtain ⟨⟨A,shape,added⟩,ori,cubic⟩ := comp
  have cover := on_template shape
  refine ⟨code M,?_,(graph_code M).symm⟩
  rcases added with rfl | ⟨e,missing,hs,ht,rfl⟩
  · exact cover.1 ⟨ori,cubic⟩
  · have edge : e ∈ insert e A := Finset.mem_insert_self ..
    have ne := ori.ne_of_nb (Or.inl edge)
    have left := cubic _ (fst_mem_supp edge)
    have right := cubic _ (snd_mem_supp edge)
    rw [deg_insert missing] at left right
    simp [ne,ne.symm] at left right
    exact read_pair cover (by omega) (by omega) ⟨ori,cubic⟩

def Dense (m : ℕ) : Prop :=
  2 ≤ (supp (graph m)).card ∧ 3*(supp (graph m)).card < 2*(graph m).card+4

instance (m : ℕ) : Decidable (Dense m) := by unfold Dense; infer_instance

private theorem dense_all : (excluded.all fun m => decide (Dense m))=true := by decide +kernel

theorem dense_of_mem {m : ℕ} (h : m ∈ excluded) : Dense m :=
  of_decide_eq_true (List.all_eq_true.1 dense_all m h)

end Seven.Bounded
