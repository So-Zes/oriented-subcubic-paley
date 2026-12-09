module

public import Draft.Core.ExteriorCodes
public import Draft.Core.BoundedMenus
public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# Explicit palettes on a bounded exterior drawing

A hundred bits encode the directed edges on ten available sites. Each
entry orders the four degree-two vertices and supplies a colouring of
all ten names for every assignment in its menu.
-/

namespace Seven.Bounded

def graph (m : ℕ) : Finset E := Finset.univ.filter (fun e => m.testBit (position e))

@[simp] theorem edge_mem {m : ℕ} {e : E} : e ∈ graph m ↔ m.testBit (position e) = true := by simp [graph]

def Entry.good (r : Entry) (k : Fin 4) (j : ℕ) : Prop :=
  (∀ e : E, r.mask.testBit (position e) = true → paley (r.col k e.1) (r.col k e.2)) ∧
    ∀ i, r.col k (r.site i) = point j i

instance (r : Entry) (k : Fin 4) (j : ℕ) : Decidable (r.good k j) := by unfold Entry.good; infer_instance

def Entry.test (r : Entry) (k : Fin 4) : Bool :=
  match r.menu.data.1[k.val]? with
  | some j => decide (r.good k j)
  | none => true

def Entry.valid (r : Entry) : Prop :=
  (∀ a b, r.site a=r.site b → a=b) ∧ (∀ i, deg (graph r.mask) (r.site i)=2) ∧
    (r.menu.data.2=true → (supp (graph r.mask)).card=4) ∧ ∀ k, r.test k=true

instance (r : Entry) : Decidable r.valid := by unfold Entry.valid; infer_instance

private theorem menu_size : ∀ m : Menu, m.data.1.length ≤ 4 := by decide +kernel

theorem Entry.read {r : Entry} (ok : r.valid) {j : ℕ} (mem : j ∈ r.menu.data.1) :
    ∃ f, QMap (graph r.mask) f ∧ f ∘ r.site = point j := by
  obtain ⟨i,bound,eq⟩ := List.mem_iff_getElem.1 mem
  let k : Fin 4 := ⟨i,lt_of_lt_of_le bound (menu_size r.menu)⟩
  have test := ok.2.2.2 k
  have key : r.menu.data.1[k.val]? = some j := by simp [k,List.getElem?_eq_getElem bound,eq]
  simp only [Entry.test,key] at test
  have given : r.good k j := of_decide_eq_true test
  exact ⟨r.col k,fun e he => given.1 e (edge_mem.1 he),funext given.2⟩

theorem paint_image {U T : Type*} [DecidableEq U] [DecidableEq T] {g : U → T} {A : Finset (U × U)}
    (inj : Set.InjOn g (supp A)) {f : U → Fin 7} (given : QMap A f) :
    ∃ F, QMap (ren g A) F ∧ ∀ v ∈ supp A, F (g v)=f v := by
  classical
  let F := fun v => if h : ∃ w ∈ supp A, g w=v then f h.choose else 0
  have agrees (v) (hv : v ∈ supp A) : F (g v) = f v := by
    have h : ∃ w ∈ supp A, g w=g v := ⟨v,hv,rfl⟩
    simp only [F,dite_eq_left h,inj h.choose_spec.1 hv h.choose_spec.2]
  exact ⟨F,qmap_ren.2 (given.congr agrees),agrees⟩

end Seven.Bounded
