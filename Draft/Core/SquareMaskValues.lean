module

public import Draft.Parts.Kernel.Slice
public import Draft.Core.PrimarySquareBits

@[expose] public section

/-!
# Checking the boundary masks against the four edges of a square

The 56 spoke masks depend on the direction, the boundary coordinate and
its corner colour. The two opposite corners are summed only after fixing
the other pair. Each group checks sixteen complete square orientations.
-/

namespace Seven.SquareValues

private def spoke0 : Vector Nat 7 := #v[
  0x0,0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x0,0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0,
  0x0]

private def spoke1 : Vector Nat 7 := #v[
  0x7fffffffffffffffffffffffe000000000000ffffffffffff8000000000000000000000000000000000000,0x7fffffffffffc000000000001ffffffffffff0000000000000000000000000000000000001ffffffffffff,0x3fffffffffffe0000000000000000000000000000000000003ffffffffffffffffffffffff,
  0x7fffffffffffc0000000000000000000000000000000000007fffffffffffffffffffffffe000000000000,0xffffffffffffffffffffffffc000000000001ffffffffffff,0x1ffffffffffffffffffffffff8000000000003fffffffffffe000000000000,
  0x3ffffffffffffffffffffffff0000000000007fffffffffffc000000000000000000000000]

private def spoke2 : Vector Nat 7 := #v[
  0x7ffe03f800003fff01fc00001fff80fe00000fffc07f000007ffe03f800003fff01fc00001fff80fe00000,0x7f01fc00001fff80fe00000fffc07f000007ffe03f800003fff01fc00001fff80fe00000fffc07f000007f,0xfe00000fffc07f000007ffe03f800003fff01fc00001fff80fe00000fffc07f000007ffe03f800003fff,
  0x7f000007ffe03f800003fff01fc00001fff80fe00000fffc07f000007ffe03f800003fff01fc00001fff80,0x3fff01fc00001fff80fe00000fffc07f000007ffe03f800003fff01fc00001fff80fe00000fffc07f,0x1fff80fe00000fffc07f000007ffe03f800003fff01fc00001fff80fe00000fffc07f000007ffe03f80,
  0xfffc07f000007ffe03f800003fff01fc00001fff80fe00000fffc07f000007ffe03f800003fff01fc000]

private def spoke3 : Vector Nat 7 := #v[
  0x68d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468,0x51a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1,0x23468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3,
  0x468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a346,0xd1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d,0x1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a,
  0x3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a34]

private def spoke4 : Vector Nat 7 := #v[
  0x0,0x0,0x0,
  0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0,0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private def spoke5 : Vector Nat 7 := #v[
  0x1ffffffffffff0000000000007fffffffffffffffffffffffe000000000000,0x3fffffffffffe000000000000ffffffffffffffffffffffffc000000000000000000000000,0x7fffffffffffc000000000001ffffffffffffffffffffffff8000000000000000000000000000000000000,
  0x3ffffffffffffffffffffffff0000000000000000000000000000000000001ffffffffffff,0x7fffffffffffffffffffffffe0000000000000000000000000000000000003fffffffffffe000000000000,0x7fffffffffffc0000000000000000000000000000000000007fffffffffffc000000000001ffffffffffff,
  0xffffffffffff8000000000003ffffffffffffffffffffffff]

private def spoke6 : Vector Nat 7 := #v[
  0x1fc07ffe00000fe03fff000007f01fff800003f80fffc00001fc07ffe00000fe03fff000007f01fff80,0xfe03fff000007f01fff800003f80fffc00001fc07ffe00000fe03fff000007f01fff800003f80fffc000,0x7f01fff800003f80fffc00001fc07ffe00000fe03fff000007f01fff800003f80fffc00001fc07ffe00000,
  0xfffc00001fc07ffe00000fe03fff000007f01fff800003f80fffc00001fc07ffe00000fe03fff000007f,0x7ffe00000fe03fff000007f01fff800003f80fffc00001fc07ffe00000fe03fff000007f01fff800003f80,0x7f000007f01fff800003f80fffc00001fc07ffe00000fe03fff000007f01fff800003f80fffc00001fc07f,
  0x3f80fffc00001fc07ffe00000fe03fff000007f01fff800003f80fffc00001fc07ffe00000fe03fff]

private def spoke7 : Vector Nat 7 := #v[
  0x162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b16,0x2c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c,0x58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58,
  0x3162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b1,0x62c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162,0x458b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c5,
  0xb162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b]

private def spokes : Vector (Vector Nat 7) 8 := #v[spoke0,spoke1,spoke2,spoke3,spoke4,spoke5,spoke6,spoke7]

private def coord (s : Bool) (i : Fin 4) : Fin 8 :=
  if s then ⟨4+i.val,by have := i.isLt; omega⟩ else ⟨i.val,by have := i.isLt; omega⟩

private def outward : Vector Nat 7 := #v[22,44,88,49,98,69,11]

private def inward : Vector Nat 7 := #v[104,81,35,70,13,26,52]

def near (s : Bool) (x : Fin 7) := if s then outward[x.val] else inward[x.val]

def spoke (s : Bool) (i : Fin 4) (x : Fin 7) := spokes[(coord s i).val][x.val]

theorem spoke_eq : ∀ s i x, spoke s i x=Slice.dig [1,7,7,7] i.val (near s x) := by decide +kernel

def any7 (f : Fin 7 → Nat) :=
  f 0 ||| (f 1 ||| (f 2 ||| (f 3 ||| (f 4 ||| (f 5 ||| f 6)))))

def fixed (o i : Nat) (x y : Fin 7) := (near (o.testBit i) x).testBit y.val

def edge (o : Nat) (i : Fin 4) (x : Fin 7) := spoke (o.testBit (4+i.val)) i x

def mask (o : Nat) :=
  any7 fun b => any7 fun d =>
    edge o 1 b &&& (edge o 3 d &&&
      ((any7 fun a => if fixed o 0 a b && fixed o 3 d a then edge o 0 a else 0) &&&
        (any7 fun c => if fixed o 1 b c && fixed o 2 c d then edge o 2 c else 0)))

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def tested (g : Fin 16) := (List.finRange 16).all fun i =>
  let n := 16*g.val+i.val
  mask n == Bounded.PrimarySquare.lookup (Fin.ofNat 256 n)

private theorem row0 : tested 0=true := by decide +kernel
private theorem row1 : tested 1=true := by decide +kernel
private theorem row2 : tested 2=true := by decide +kernel
private theorem row3 : tested 3=true := by decide +kernel
private theorem row4 : tested 4=true := by decide +kernel
private theorem row5 : tested 5=true := by decide +kernel
private theorem row6 : tested 6=true := by decide +kernel
private theorem row7 : tested 7=true := by decide +kernel
private theorem row8 : tested 8=true := by decide +kernel
private theorem row9 : tested 9=true := by decide +kernel
private theorem row10 : tested 10=true := by decide +kernel
private theorem row11 : tested 11=true := by decide +kernel
private theorem row12 : tested 12=true := by decide +kernel
private theorem row13 : tested 13=true := by decide +kernel
private theorem row14 : tested 14=true := by decide +kernel
private theorem row15 : tested 15=true := by decide +kernel

private theorem groups : ∀ (n : Nat) (h : n<16), tested ⟨n,h⟩=true
  | 0, _ => row0
  | 1, _ => row1
  | 2, _ => row2
  | 3, _ => row3
  | 4, _ => row4
  | 5, _ => row5
  | 6, _ => row6
  | 7, _ => row7
  | 8, _ => row8
  | 9, _ => row9
  | 10, _ => row10
  | 11, _ => row11
  | 12, _ => row12
  | 13, _ => row13
  | 14, _ => row14
  | 15, _ => row15
  | _+16, h => by omega

theorem checked (o : Fin 256) : mask o.val=Bounded.PrimarySquare.lookup o := by
  let hi : Fin 16 := ⟨o.val/16,by have := o.isLt; omega⟩
  let lo : Fin 16 := ⟨o.val%16,Nat.mod_lt _ (by decide)⟩
  have ok := List.all_eq_true.1 (groups hi.val hi.isLt) lo (List.mem_finRange _)
  change (mask (16*hi.val+lo.val) == Bounded.PrimarySquare.lookup (Fin.ofNat 256 (16*hi.val+lo.val)))=true at ok
  have eq : 16*hi.val+lo.val=o.val := Nat.div_add_mod o.val 16
  simpa only [eq,Fin.ofNat_val_eq_self] using beq_iff_eq.mp ok

end Seven.SquareValues
