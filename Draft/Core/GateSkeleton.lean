module

public import Draft.Core.Pentagon
public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# The numbered internal graph of a gate

An ordinary marked arc gets one private vertex, and a run gets two in the
order of its reversed physical path. A support-injective placement of
these vertices preserves short cycles and pairs of pentagons sharing an
edge, without imposing any injectivity on exterior names.
-/

namespace Seven.GateTable

open Finset

inductive Mode where
  | direct | mark | run
deriving DecidableEq

abbrev Vertex (V : Type*) := Sum V ((V × V) × Bool)

def links {V : Type*} [DecidableEq V] (m : Mode) (e : V × V) : Finset (Vertex V × Vertex V) :=
  let x := Sum.inl e.1
  let y := Sum.inl e.2
  let a := Sum.inr (e,false)
  let b := Sum.inr (e,true)
  match m with
  | .direct => {(x,y)}
  | .mark => {(y,a),(a,x)}
  | .run => {(y,a),(a,b),(b,x)}

def skeleton {V : Type*} [DecidableEq V] (A : Finset (V × V)) (mode : V × V → Mode) :=
  A.biUnion fun e => links (mode e) e

theorem centre_support {V : Type*} [DecidableEq V] {A : Finset (V × V)} {mode : V × V → Mode} {v : V}
    (h : Sum.inl v ∈ supp (skeleton A mode)) : v ∈ supp A := by
  obtain ⟨z,h | h⟩ := mem_supp.1 h
  all_goals obtain ⟨e,mem,inside⟩ := mem_biUnion.1 h
  all_goals have either : v=e.1 ∨ v=e.2 := by cases km : mode e <;> simp [links,km] at inside <;> grind
  all_goals exact either.elim (fun eq => eq.symm ▸ fst_mem_supp mem) (fun eq => eq.symm ▸ snd_mem_supp mem)

theorem arm_support {V : Type*} [DecidableEq V] {A : Finset (V × V)} {mode : V × V → Mode}
    {e : V × V} {right : Bool} (h : Sum.inr (e,right) ∈ supp (skeleton A mode)) :
    e ∈ A ∧ mode e ≠ .direct ∧ (right=true → mode e=.run) := by
  obtain ⟨z,h | h⟩ := mem_supp.1 h
  all_goals obtain ⟨f,hf,inside⟩ := mem_biUnion.1 h
  all_goals cases km : mode f <;> simp [links,km] at inside <;> grind

section Geometry
variable {V W : Type*} [DecidableEq V]
variable {A : Finset (V × V)} {B : Finset (W × W)} {f : V → W}

omit [DecidableEq V] in
private theorem near_map (edges : ∀ e ∈ A, (f e.1,f e.2) ∈ B) {x y : V} (near : Nb A x y) :
    Nb B (f x) (f y) := near.imp (edges (x,y)) (edges (y,x))

theorem pull_girth (edges : ∀ e ∈ A, (f e.1,f e.2) ∈ B) (inj : Set.InjOn f ↑(supp A))
    (girth : Girth5 B) : Girth5 A := by
  constructor
  · intro a b c ab bc ac
    exact girth.three _ _ _ (near_map edges ab) (near_map edges bc) (near_map edges ac)
  · intro a b c d ac bd ab bc cd da
    exact girth.four _ _ _ _ (fun eq => ac (inj ab.left_mem cd.left_mem eq))
      (fun eq => bd (inj ab.right_mem cd.right_mem eq)) (near_map edges ab) (near_map edges bc)
      (near_map edges cd) (near_map edges da)

private theorem pent_map (edges : ∀ e ∈ A, (f e.1,f e.2) ∈ B) (inj : Set.InjOn f ↑(supp A))
    {x a b c y : V} (p : PentPath A x a b c y) : PentPath B (f x) (f a) (f b) (f c) (f y) := by
  obtain ⟨nd,xa,ab,bc,cy⟩ := p
  have inA : ∀ z ∈ [x,a,b,c,y], z ∈ supp A := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact xa.left_mem
    · exact xa.right_mem
    · exact ab.right_mem
    · exact bc.right_mem
    · exact cy.right_mem
  have nd' := List.Nodup.map_on (fun i hi j hj eq => inj (inA i hi) (inA j hj) eq) nd
  exact ⟨by simpa using nd',near_map edges xa,near_map edges ab,near_map edges bc,near_map edges cy⟩

theorem pull_separation (edges : ∀ e ∈ A, (f e.1,f e.2) ∈ B) (inj : Set.InjOn f ↑(supp A))
    (sep : NoSharedPentagon B) : NoSharedPentagon A := by
  intro x y a b c p q r xy first last
  obtain ⟨one,two,three⟩ := sep _ _ _ _ _ _ _ _ (near_map edges xy) (pent_map edges inj first) (pent_map edges inj last)
  exact ⟨inj first.2.1.right_mem last.2.1.right_mem one,inj first.2.2.1.right_mem last.2.2.1.right_mem two,
    inj first.2.2.2.1.right_mem last.2.2.2.1.right_mem three⟩

end Geometry
end Seven.GateTable
