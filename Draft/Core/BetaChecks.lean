module

public import Draft.Core.BetaOuter

@[expose] public section

/-!
# Conditions checked for a six-site beta patch next to a square

The first remaining square port is normalized to zero, or the other
one if the first is identified with a subdivision vertex. When both
are identified, the first subdivision vertex is set to zero. Each test
intersects two masks of the possible labels at the missing arc.
-/

namespace Seven.BetaChart

open SquareMasks

structure Key where
  o : Fin 256
  i : Fin 4
  j : Fin 4
  k : Fin 4
  l : Fin 4
  left : Array ℕ
  right : Array ℕ

def Key.lhs (r : Key) (b : Fin 7) : ℕ := r.left[b.val]?.getD 0

def Key.rhs (r : Key) (a : Fin 7) : ℕ := r.right[a.val]?.getD 0

def sel (s : Bool) (z w : Fin 7) : Fin 7 := if s then z else w

def Key.contacts (e : Key) (p q : Bool) : Prop :=
  (∀ (x y : Bool) (v a b : Fin 7), e.lhs v &&& outerRow p q x y a b ≠ 0) ∧
  (∀ (toLeft first x : Bool) (a : Fin 7), ∃ z w : Fin 7,
    incident x (sel (!first) z w) a ∧
      (if toLeft then e.rhs (sel first z w) else e.lhs (sel first z w)) &&& row p q z w ≠ 0) ∧
  (∀ swapped : Bool, ∃ w : Fin 7, (if swapped then e.rhs w else e.lhs w) &&& row p q 0 w ≠ 0)

instance (e : Key) (p q : Bool) : Decidable (e.contacts p q) := by
  unfold Key.contacts
  infer_instance

def Key.facts (e : Key) : Prop :=
  [e.i,e.j,e.k,e.l].Nodup ∧
    (∀ v : Fin 7, e.lhs v = squarePair (squareMask e.o.val) e.i e.j e.k 0 v ∧
      e.rhs v = squarePair (squareMask e.o.val) e.i e.j e.k v 0) ∧
    ∀ p q, e.contacts p q

instance (e : Key) : Decidable e.facts := by unfold Key.facts; infer_instance

def Key.valid (e : Key) := decide e.facts

/-- Two functions specify the labels at the unrequested square positions.
Their arguments are the labels of the two subdivision vertices. -/
def Key.Solution (e : Key) (r t : Bool) (L R : Fin 7 → Fin 7 → Fin 7) (P : Fin 7 → Fin 7 → Prop) : Prop :=
  ∃ p q u v z w c, Conditions r t p q u v z w ∧ P z w ∧
    Fits e.o.val c (label e.i e.j e.k p q (L z w) (R z w))

theorem Key.open_zero (e : Key) (good : e.facts) (r t x y : Bool) (v a b : Fin 7) :
    e.Solution r t (fun _ _ => 0) (fun _ _ => v) (fun z w => incident x z a ∧ incident y w b) := by
  have meet := (good.2.2 r t).1 x y v a b
  rw [(good.2.1 v).1,outer_eq] at meet
  obtain ⟨p,q,c,hit,fit⟩ := square_meets meet
  obtain ⟨u,h,z,w,core,za,wb⟩ := grow_bit hit
  exact ⟨p,q,u,h,z,w,c,core,⟨za,wb⟩,fit⟩

theorem Key.half_zero (e : Key) (good : e.facts) (r t toLeft first x : Bool) (a : Fin 7) :
    e.Solution r t (fun z w => if toLeft then sel first z w else 0)
      (fun z w => if toLeft then 0 else sel first z w) (fun z w => incident x (sel (!first) z w) a) := by
  obtain ⟨z,w,free,meet⟩ := (good.2.2 r t).2.1 toLeft first x a
  have hit : squarePair (squareMask e.o.val) e.i e.j e.k (if toLeft then sel first z w else 0)
      (if toLeft then 0 else sel first z w) &&& row r t z w ≠ 0 := by
    cases toLeft
    · simpa [(good.2.1 _).1] using meet
    · simpa [(good.2.1 _).2] using meet
  obtain ⟨p,q,c,h,fit⟩ := square_meets hit
  obtain ⟨u,v,core⟩ := row_bit r t z w p q h
  exact ⟨p,q,u,v,z,w,c,core,free,fit⟩

theorem Key.closed (e : Key) (good : e.facts) (r t swapped : Bool) :
    e.Solution r t (sel (!swapped)) (sel swapped) (fun _ _ => True) := by
  obtain ⟨w,meet⟩ := (good.2.2 r t).2.2 swapped
  have hit : squarePair (squareMask e.o.val) e.i e.j e.k (sel (!swapped) 0 w)
      (sel swapped 0 w) &&& row r t 0 w ≠ 0 := by
    cases swapped
    · simpa [sel,(good.2.1 _).1] using meet
    · simpa [sel,(good.2.1 _).2] using meet
  obtain ⟨p,q,c,h,fit⟩ := square_meets hit
  obtain ⟨u,v,core⟩ := row_bit r t 0 w p q h
  exact ⟨p,q,u,v,0,w,c,core,True.intro,fit⟩

end Seven.BetaChart
