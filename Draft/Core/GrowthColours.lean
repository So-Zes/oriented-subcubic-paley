module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-! Four selected bit positions for reading every lane of a palette mask at once. -/

namespace Seven.Bounded.GrowthBits

structure Word (width : Nat) where
  a : Fin width
  b : Fin width
  c : Fin width
  d : Fin width

def Word.mask {width : Nat} (w : Word width) :=
  2^w.a.val ||| (2^w.b.val ||| (2^w.c.val ||| 2^w.d.val))

def Word.shifts {width : Nat} (w : Word width) (pg : Nat) :=
  (pg >>> w.a.val) ||| ((pg >>> w.b.val) ||| ((pg >>> w.c.val) ||| (pg >>> w.d.val)))

def Word.hits {width : Nat} (w : Word width) (m : Nat) :=
  m.testBit w.a.val || (m.testBit w.b.val || (m.testBit w.c.val || m.testBit w.d.val))

def lane (width pg k : Nat) := (pg >>> (width*k))%(2^width)

private theorem bit_at {width : Nat} (pg k : Nat) (i : Fin width) :
    (lane width pg k).testBit i.val = (pg >>> i.val).testBit (width*k) := by
  calc (lane width pg k).testBit i.val
      = (decide (i.val<width) && (pg >>> (width*k)).testBit i.val) := Nat.testBit_mod_two_pow ..
    _ = pg.testBit (width*k+i.val) := by
      rw [decide_eq_true i.isLt,Bool.true_and,Nat.testBit_shiftRight]
    _ = _ := by rw [Nat.testBit_shiftRight, Nat.add_comm (width*k)]

theorem Word.read {width : Nat} (w : Word width) (pg k : Nat) :
    w.hits (lane width pg k) = (w.shifts pg).testBit (width*k) := by
  simp only [Word.hits,Word.shifts,Nat.testBit_or,bit_at]

private theorem joint {a b i : Nat} (left : a.testBit i=true) (right : b.testBit i=true) : a &&& b ≠ 0 := by
  intro zero
  have e := congrArg (fun n : Nat => n.testBit i) zero
  simp [Nat.testBit_and,left,right] at e

theorem Word.nonzero {width : Nat} (w : Word width) (m : Nat) (h : w.hits m=true) : w.mask &&& m ≠ 0 := by
  have mem (n : Nat) (choice : w.a.val=n ∨ w.b.val=n ∨ w.c.val=n ∨ w.d.val=n) :
      w.mask.testBit n=true := by
    simpa only [Word.mask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] using choice
  simp only [Word.hits,Bool.or_eq_true] at h
  rcases h with ha | hb | hc | hd
  · exact joint (mem _ (.inl rfl)) ha
  · exact joint (mem _ (.inr (.inl rfl))) hb
  · exact joint (mem _ (.inr (.inr (.inl rfl)))) hc
  · exact joint (mem _ (.inr (.inr (.inr rfl)))) hd

end Seven.Bounded.GrowthBits

/-!
# Additional six-vertex colourings for bounded enlarged squares

The low nine bits give the normalized boundary. The next six three-bit
fields give the two new colours followed by the four original corners.
-/

namespace Seven.Bounded.GrowthSupport

private def classes : Array (Nat × Nat) := #[
  (0xfdfbf7efdfbf00fdfbf7efdfbf00fdfbf7efdfbf00fdfbf7efdfbf00fdfbf7efdfbf00fdfbf7efdfbf00,0x20000000000800000000000002000000000000000000000000000020000000000404000000000000000),
  (0xfdfbf7efdfbf00fdfbf7efdfbf00fdfbf7efdfbf00fdfbf7efdfbf00fdfbf7efdfbf00fdfbf7efdfbf00,0x4020000000000800000000000000000000000000000000400000000020000000000004000000000000000),
  (0xffffffffffff80ffffffffffff80ffffffffffff80ffffffffffff80ffffffffffff80ffffffffffff80,0x2000000000000000000000000000000000000000000100000000000000),
  (0xd1ba1a68fad0d51d147de834346e869a3eb4471b7a3d1a23238dbd1e8d118d51d147de834fefefefefefe,0x10040000200000000000004810000080000002804000061004000000020201200081000041000000000100),
  (0x23a28fbd168d1f8d468cd0d34fefe7e76c6de1b7e351a23633fba8fbdb7af97dfcfde8bdec000000000000,0x120002000000000020508100000080000020000000c0004000000008000000000040001001004402100),
  (0x2cb6bc00bb1f00588b9f15df4f6c6dcfcfefe7a01662e6c772cb7bf3ebbbf9edb5f8bdf9fc000000000000,0x80008003800400000000000000200000002000081004200008000000000001000001084000001500),
  (0x3bafbf9fbd1797cfdedf47dec6a8e8a3ef41a3f77475f7f5f0d1ba1a68fad11c6de8f4688c000000000000,0x4000000008000000000000008000008000004000000080004080081000020011001000111001004402100),
  (0x3f7efdfbf7efefdfbf7efdfbfbf7efdfbf7efefdfbf7efdfbfbf7efdfbf7efefdfbf7efdfbfbf7efdfbf7e,0x80000000000000000000000000000000000000000000004000000000000),
  (0x3fbdb6bb1fbf1bdf17dbdf9f4f8b6dae022ac7c7f7f7d7177163e2fb6b0189bde00598f9b0000000000000,0x20000000800000000020000020000000000008000408000000300000040044004d084000001500),
  (0x3fbfbfbfbfbf9fdfdfdfdfdfcfefefefefefe7f7f7f7f7f7f3fbfbfbfbfbf9fdfdfdfdfdfc000000000000,0x4000000000000000000000000000000000000004000000000000000000020000820000400000),
  (0x3fbfbfbfbfbf9fdfdfdfdfdfcfefefefefefe7f7f7f7f7f7f3fbfbfbfbfbf9fdfdfdfdfdfc000000000000,0x4000002000000000000000000000000000000000000000000000000000020000820000000400),
  (0x3fbfbfbfbfbf9fdfdfdfdfdfcfefefefefefe7f7f7f7f7f7f3fbfbfbfbfbf9fdfdfdfdfdfcfefefefefefe,0x4000000000000000000000000000000000100),
  (0x516fd403447cc023347c6bb5f5d1db3f3ffffae0288d9f1aed16ffcfbd77febb7ea37fe7fe000000000000,0x20800004a80008008000000008002040000000004000000510280000008000440000800001101000401600),
  (0x516fd403447cc023347c6bb5f5d1db3f3ffffae0288d9f1aed16ffcfbd77febb7ea37fe7fe000000000000,0x248000040000030000020400002400c0000000004000000512080000000001000010000001001000109600),
  (0x516fd403447cc023347c6bb5f5d1db3f3ffffae0288d9f1aed16ffcfbd77febb7ea37fe7fe000000000000,0x208000000080090080000400002c2080000000004000000512000000000001000010000001001000109600),
  (0x68f8d36bd0037ce8b7e801aa3a3e34daf400dddac0688d9d1eed603446ce8fce8b7e801aa3ffffffffffff,0x120300102c288000000000000040000008200004000000000000000b0800002110800d854c000000000000),
  (0x68f8d36bd0037ce8b7e801aa3a3e34daf400dddac0688d9d1eed603446ce8fce8b7e801aa3ffffffffffff,0x1007008025a88100000004000000000000040200300000000000060208100020140121814c000000000000),
  (0x68f8d36bd0037ce8b7e801aa3a3e34daf400dddac0688d9d1eed603446ce8fce8b7e801aa3ffffffffffff,0x1003001024088100000004100000000008600204200000000000000b08000021140025854c000000000000),
  (0x7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7e,0x1000000000000000000000000000000000000000000000000000000000000000000400000000000000000),
  (0x7fd76fd46ffcf77f69b7fe75fe745bf400d51f3f3fff7a6aee8f8d36bd003776b01a236746000000000000,0x200002000108009000000000082400400000000000001000200000008000080101440099001000509400),
  (0x7fd76fd46ffcf77f69b7fe75fe745bf400d51f3f3fff7a6aee8f8d36bd003776b01a236746000000000000,0x88000000000000000000000000400400000800000041000200001009000080001440091001000109600),
  (0x7fffffffffe03ffffffffff01ffffffffff80ffffffffffc07fffffffffe03ffffffffff01ffffffffff80,0x1000000000000000000000000000000000000000000000000000000000000010000000000000),
  (0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000,0x1000000000400),
  (0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0)]

def base (g : Fin 24) := (classes[g.val]?.getD (0,0)).1

def extra (g : Fin 24) := (classes[g.val]?.getD (0,0)).2

def cover (g : Fin 24) := base g ||| extra g

structure Row where
  o : Fin 256
  i : Fin 4
  j : Fin 4
  x : Bool
  y : Bool
  group : Fin 24
  samples : List Nat

def boundary (w : Nat) := w%512

def label (w t : Nat) : Fin 7 := Fin.ofNat 7 ((w >>> (9+3*t))%8)

def corner (w : Nat) (k : Fin 4) := label w (2+k.val)

def oldBoundary (r : Row) (w : Nat) (k : Fin 4) :=
  if k=r.i then label w 0 else if k=r.j then label w 1 else point (boundary w) k

def directed (s : Bool) (a b : Fin 7) := if s then arcTest a b else arcTest b a

def Row.test (r : Row) (w : Nat) : Bool :=
  arcTest (label w 1) (label w 0) &&
    (directed r.x (label w 0) (point (boundary w) r.i) &&
      (directed r.y (label w 1) (point (boundary w) r.j) &&
        (List.finRange 4).all fun k =>
          directed (r.o.val.testBit k.val) (corner w k) (corner w (k+1)) &&
          directed (r.o.val.testBit (4+k.val)) (corner w k) (oldBoundary r w k)))

def mask : List Nat → Nat
  | [] => 0
  | w::l => 2^(boundary w) ||| mask l

def Row.checked (r : Row) := (mask r.samples == extra r.group) && r.samples.all r.test

theorem bit_eq (l : List Nat) (n : Nat) :
    (mask l).testBit n = true ↔ ∃ w ∈ l, boundary w = n := by
  induction l with
  | nil => simp [mask]
  | cons w l ih =>
    simp only [mask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      ih,List.mem_cons]
    constructor
    · rintro (eq | ⟨v,hv,eq⟩)
      · exact ⟨w,Or.inl rfl,eq⟩
      · exact ⟨v,Or.inr hv,eq⟩
    · rintro ⟨v,(rfl | hv),eq⟩
      · exact Or.inl eq
      · exact Or.inr ⟨v,hv,eq⟩

end Seven.Bounded.GrowthSupport
