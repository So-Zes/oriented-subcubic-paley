module

public import Draft.Core.Requests
public import Draft.Parts.Arcs.Patch
public import Draft.Core.PairTable

@[expose] public section

/-!
# Requests specified by the numbers of patch ports

A finite patch uses an injection of the indices of its ports into the
original graph. Images of its requests preserve disjointness, strict size
bounds and directed incidences, including endpoints isolated by deletion.
-/

namespace Seven
namespace NamedQuery
open PairTable

variable {V : Type*} [DecidableEq V]

def push (p : V → ℕ) (e : V × V) : ℕ × ℕ := (p e.1,p e.2)

def Matched (A : Finset (V × V)) : Prop :=
  (∀ e ∈ A, e.1 ≠ e.2) ∧ ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Apart e f

omit [DecidableEq V] in
theorem Matched.mono {A B : Finset (V × V)} (h : Matched B) (i : A ⊆ B) : Matched A :=
  ⟨fun _ he => h.1 _ (i he), fun _ he _ hf => h.2 _ (i he) _ (i hf)⟩

omit [DecidableEq V] in
theorem apart_images (p : V → ℕ) (inj : Function.Injective p) {e f : V × V} (h : Apart e f) :
    Disjoint (portPair (push p e)) (portPair (push p f)) := by
  obtain ⟨n₁,n₂,n₃,n₄⟩ := h
  apply Finset.disjoint_left.2
  intro v he hf
  simp only [portPair,push,Finset.mem_insert,Finset.mem_singleton] at he hf
  rcases he with e | e <;> rcases hf with f | f
  · exact n₁ (inj (e.symm.trans f))
  · exact n₂ (inj (e.symm.trans f))
  · exact n₃ (inj (e.symm.trans f))
  · exact n₄ (inj (e.symm.trans f))

omit [DecidableEq V] in
theorem matched_image {A : Finset (V × V)} (h : Matched A) (p : V → ℕ) (inj : Function.Injective p) :
    SeparatePorts (A.image (push p)) ∧ ∀ e ∈ A.image (push p), e.1 ≠ e.2 := by
  refine ⟨?_,?_⟩
  · intro e he f hf ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.1 he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.1 hf
    exact apart_images p inj (h.2 _ ha _ hb fun eq => ne (congrArg (push p) eq))
  · intro e he equ
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.1 he
    exact h.1 _ ha (inj equ)

theorem realize {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (inner : ObstructionTipSquare) (ends : ShortAfterErase) (girth : Girth5 G)
    {X : Finset ℕ} (sub : X ⊆ supp G) (p : V → ℕ) (inj : Function.Injective p)
    (outer : ∀ v, OuterAt G X (p v)) (D R : Finset (V × V))
    (matchable : Matched (D ∪ R)) (one : D.card ≤ 1) (size : R.card < X.card)
    (allowed : ∀ e ∈ D, (p e.2,p e.1) ∉ G) :
    ∃ f, QMap (del G X) f ∧ (∀ e ∈ D, paley (f (p e.1)) (f (p e.2))) ∧
      ∀ e ∈ R, f (p e.1) ≠ f (p e.2) := by
  let arcs := D.image (push p)
  let paths := R.image (push p)
  have union : arcs ∪ paths = (D ∪ R).image (push p) := by
    rw [Finset.image_union]
  have ⟨separate,distinct⟩ := matched_image matchable p inj
  rw [← union] at separate distinct
  have ports {e} (he : e ∈ arcs ∪ paths) {v} (hv : v ∈ portPair e) : OuterAt G X v := by
    rw [union] at he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.1 he
    simp only [push, portPair, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> apply outer
  obtain ⟨f,map,inequalities⟩ := h.requests s inner ends girth sub arcs paths
    (Finset.card_image_le.trans one) (Finset.card_image_le.trans_lt size) separate distinct
    (fun _ he _ hv => ports he hv) (fun e he => by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.1 he
      exact allowed _ ha)
  exact ⟨f,(qmap_union.1 map).1,fun e he => (qmap_union.1 map).2 _ (Finset.mem_image_of_mem _ he),
    fun e he => inequalities _ (Finset.mem_image_of_mem _ he)⟩

end NamedQuery
end Seven
