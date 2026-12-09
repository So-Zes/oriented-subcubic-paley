module

public import Draft.Core.CapNumbering

@[expose] public section

/-! # The cost of a labelled cap arc is its true physical width

An original arc has zero interior names. A marked arc cannot also be an
original edge by girth five. On a cluster the physical move over an old
key is unique, and the actual width distinguishes its single or paired arms.
-/

namespace Seven.MoveFamily

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X)

noncomputable def owner (e : ℕ × ℕ) : Option LegMove := by
  classical
  exact if h : ∃ m ∈ F.moves, m.old=e then some (Classical.choose h) else none

theorem owner_found {e : ℕ × ℕ} {m : LegMove} (mark : F.owner e=some m) : m ∈ F.moves ∧ m.old=e := by
  classical
  unfold owner at mark
  split at mark
  next h => exact Option.some.inj mark ▸ Classical.choose_spec h
  next => contradiction

theorem owner_empty {e : ℕ × ℕ} (mark : F.owner e=none) : ∀ m ∈ F.moves, m.old≠e := by
  classical
  intro m hm eq
  have ex : ∃ n ∈ F.moves, n.old=e := ⟨m,hm,eq⟩
  simp only [owner,dite_eq_left ex] at mark
  exact Option.some_ne_none _ mark

def armWidth : Option LegMove → Fin 3
  | none => 0
  | some m => if m.first=m.last then 1 else 2

private theorem singleton_edge {e : ℕ × ℕ} {x y : ℕ} (dir : Endpoints e x y) :
    Nb ({e} : ArcPin.ArcSet) x y := by rcases dir with rfl | rfl <;> simp [Nb]

theorem width_owner (orig : Oriented G) (legal : Oriented F.graph) (girth : Girth5 G) {e : ℕ × ℕ}
    (he : e ∈ F.graph) {x y : ℕ} (dir : Endpoints e x y) (unique : ∀ m ∈ F.moves, ∀ t ∈ F.moves,
      m.old=e → t.old=e → m=t) : width orig legal (x,y) = armWidth (F.owner e) := by
  let D := vertices orig legal x y
  have single : ({e} : ArcPin.ArcSet) ⊆ F.graph := singleton_subset_iff.2 he
  have xy : Nb F.graph x y := (singleton_edge dir).mono single
  obtain ⟨path,upper,history⟩ := path_data orig legal xy
  have marked {z : ℕ} (inD : z ∈ D) : ∃ m ∈ F.moves, m.old=e ∧ (D.length=2 ↔ m.first≠m.last) := by
    obtain ⟨m,hm,atEdge,_,kind⟩ := history z inD
    exact ⟨m,hm,mem_singleton.1 (key_on hm single legal (singleton_edge dir) atEdge),kind⟩
  cases mark : F.owner e with
  | none =>
    apply Fin.ext
    change D.length=0
    by_contra ne
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0<D.length))
    obtain ⟨m,hm,key,_⟩ := marked hz
    exact F.owner_empty mark _ hm key
  | some m =>
    obtain ⟨hm,key⟩ := F.owner_found mark
    have live : D ≠ [] := by
      intro gone
      have p : Theta.Path G x y D := path
      rw [gone] at p
      have adjacent : Nb G x y := List.isChain_pair.1 p.steps
      have edge : Nb G e.1 e.2 := by
        rcases dir with rfl | rfl
        exacts [adjacent,adjacent.symm]
      have same : Nb G m.old.1 m.old.2 := key.symm ▸ edge
      exact (F.valid m hm).remote girth same.symm
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ live
    obtain ⟨t,ht,old,mode⟩ := marked hz
    have eq := unique t ht m hm old key
    subst t
    have positive := List.length_pos_iff.2 live
    change D.length≤2 at upper
    apply Fin.ext
    change D.length=(armWidth (some m)).val
    by_cases ordinary : m.first=m.last
    · have no : D.length≠2 := fun h => mode.1 h ordinary
      simp [armWidth,ordinary]
      omega
    · simpa [armWidth,ordinary] using mode.2 ordinary

end Seven.MoveFamily
