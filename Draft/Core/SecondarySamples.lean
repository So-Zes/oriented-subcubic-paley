module

public import Draft.Core.PrimarySquareBits

@[expose] public section

/-!
# Checking the two absorbed colours for each enlarged square

Six bits per normalized boundary give the colours of the two new vertices.
The corresponding boundary of the old square is translated back to zero
before looking up its bit. Each listed class supplies the original strategy mask.
-/

namespace Seven.SquareGrow.Samples
open Bounded

structure Entry where
  o : Fin 256
  i : Fin 4
  j : Fin 4
  x : Bool
  y : Bool
  group : Fin 24
  witness : Nat

def labels (a b c : Fin 7) (k : Fin 4) : Fin 7 :=
  match k.val with
  | 0 => 0
  | 1 => a
  | 2 => b
  | _ => c

def Entry.sample (e : Entry) (sq ac : Nat) (a b c : Fin 7) : Bool :=
  let n := 49*a.val+7*b.val+c.val
  let pick := (e.witness >>> (6*n)) % 64
  let p := Fin.ofNat 7 (pick / 7)
  let q := Fin.ofNat 7 pick
  let boundary := labels a b c
  let old (k : Fin 4) := if k=e.i then p else if k=e.j then q else boundary k
  let box := 49*(old 1-old 0).val+7*(old 2-old 0).val+(old 3-old 0).val
  !(ac.testBit n) || (GrowthSupport.directed true q p &&
    (GrowthSupport.directed e.x p (boundary e.i) &&
      (GrowthSupport.directed e.y q (boundary e.j) && sq.testBit box)))

def Entry.testOn (e : Entry) (sq ac : Nat) : Bool :=
  (List.finRange 7).all fun a =>
    (List.finRange 7).all fun b =>
      (List.finRange 7).all fun c => e.sample sq ac a b c

theorem Entry.tested (e : Entry) (sq ac : Nat) (h : e.testOn sq ac=true) (a b c : Fin 7) :
    e.sample sq ac a b c=true := by
  unfold Entry.testOn at h
  have first := List.all_eq_true.1 h a (List.mem_finRange a)
  have second := List.all_eq_true.1 first b (List.mem_finRange b)
  exact List.all_eq_true.1 second c (List.mem_finRange c)

def Entry.checked (e : Entry) : Bool :=
  e.testOn (PrimarySquare.lookup e.o) (GrowthSupport.base e.group)

end Seven.SquareGrow.Samples
