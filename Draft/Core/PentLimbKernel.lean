module

public import Draft.Core.EndGateCompute

@[expose] public section

/-! # Boundary words of a three-site limb

The two internal vertices next to the second hub form a two-site
subpath. Its seven-by-seven table can be shared over all possible
first vertices. The spread word reserves a whole three-colour block
for each admissible pair on the other limb.
-/

namespace Seven.ThreeLimb.Words
open EndGate.Compute

def fixed (s i : Nat) (a b : C) := (near (s.testBit i) a).testBit b.val

def two (s : Nat) (a b : C) : Nat :=
  any7 fun x => guarded (fixed s 0 a x) (Slice.copies 7 127 (near (s.testBit 3) x) 7 &&&
    any7 fun y => guarded (fixed s 1 x y && fixed s 2 y b) (Slice.copies 7 (near (s.testBit 4) y) 127 7))

def middle (s : Fin 128) : C → C → Nat :=
  let signs := s.val/2%8 + 8*(s.val/32)
  let table := Vector.ofFn fun a : C => Vector.ofFn (two signs a)
  fun a b => table[a.val][b.val]

def labels (s : Fin 128) (a b : C) : Nat :=
  any7 fun x => guarded (fixed s.val 0 a x)
    (Slice.copies 49 (middle s x b) (near (s.val.testBit 4) x) 7)

def hub (a : C) (j : Fin 3) : C := a + (if j=0 then 1 else if j=1 then 2 else 4)

def spread (m : Nat) := Slice.copies 343 1 (m % 2^49) 49

def check (s : Fin 128) (ds ws : Array Nat) : Bool :=
  (List.finRange 7).all fun a => (List.finRange 3).all fun d =>
    let m := ds[3*a.val+d.val]?.getD 0
    m == labels s a (hub a d) && decide (m < 2^343) && ws[3*a.val+d.val]?.getD 0 == spread m

end Seven.ThreeLimb.Words
