module

public import Draft.Core.BetaChart
public import Draft.Core.GrownCheck

@[expose] public section

/-!
# The beta-patch pair relations

A row encodes all 49 pairs of labels at the ends of the removed arc for
fixed labels at the two subdivision vertices. Taking the union over the
subdivision labels gives boundary relations for arbitrary cut directions.
-/

namespace Seven.BetaChart
open SquareMasks

def Conditions (r t : Bool) (p q u v z w : Fin 7) : Prop :=
  paley p v ∧ paley u q ∧ paley u v ∧ incident (!r) p z ∧ incident (!r) z u ∧
    incident (!t) q w ∧ incident (!t) w v

instance (r t : Bool) (p q u v z w : Fin 7) : Decidable (Conditions r t p q u v z w) := by
  unfold Conditions
  infer_instance

theorem Conditions.map {r t : Bool} {p q u v z w : Fin 7} (given : Conditions r t p q u v z w) :
    QMap (core r t).toFinset ![p,q,u,v,z,w] := by
  cases r <;> cases t <;>
    simpa [Conditions,core,path,and_left_comm,and_assoc,and_comm] using given

private def data : Array ℕ := #[
  0x1814009000000, 0x1400008000000, 0x811000000000, 0x8c00000, 0x4001800000, 0xd000000000, 0xd00000000000,
  0x68, 0x1400110000041, 0x10000021, 0x1100000000040, 0xd0000000, 0x400180000000, 0xd00000000000,
  0x68, 0x2880, 0x110000001a1, 0x1000002100, 0x89, 0xd000000000, 0x18000000020,
  0x1800000002000, 0x2880, 0x8c000, 0x110000001a100, 0x100000014000, 0x8900, 0xd00000000000,
  0x68, 0x4041, 0x8c000, 0x8c00000, 0x1814009, 0x1400008, 0x890000,
  0x89000000, 0x2880, 0x400180, 0x8c00000, 0xd0000000, 0x181400900, 0x140000800,
  0x14000080000, 0x8110000000, 0x8c000, 0x40018000, 0xd0000000, 0xd000000000, 0x18140090000,
  0x509000c00000, 0x14001000000, 0x1000009000000, 0x818000000000, 0x1810000000000, 0x1100008000000, 0x4001400000,
  0x400140000000, 0x9000c0000028, 0x1400100000000, 0x110000001, 0x1800000000040, 0x1000000000041, 0x10000009,
  0x1000000900, 0x14000000020, 0xc000002848, 0x10000000021, 0x11000000100, 0xc1, 0x181,
  0x18100, 0x100000090000, 0x1400000002000, 0xc00000084880, 0x1000000002100, 0x1100000010000, 0x8180,
  0x818000, 0x1810000, 0x9000008, 0x4021, 0x8488060, 0x14001, 0x1000009,
  0x100000900, 0x81800000, 0x181000000, 0x110000800, 0x402100, 0x58802080, 0x1400100,
  0x140010000, 0x10000090000, 0x8180000000, 0x18100000000, 0x11000080000, 0x40014000, 0x509000c000,
  0x80082000, 0x110006880, 0x1008c180, 0x0, 0xd0014080, 0x0, 0x0,
  0x0, 0x8008004000, 0x1100048c000, 0x1008c18000, 0x0, 0xd001408000, 0x0,
  0x0, 0x0, 0x800010400000, 0x1100048c00000, 0x1000d1800000, 0x0, 0xd00140800000,
  0x14080000068, 0x0, 0x0, 0x1040000040, 0x40d0000009, 0xd180000008, 0x0,
  0x0, 0x1408000002880, 0x0, 0x0, 0x104000000080, 0x40d000000900, 0xd18000000800,
  0x1800000080068, 0x0, 0x80000008c021, 0x0, 0x0, 0x400000008008, 0xd00000090020,
  0x9002068, 0x80028c1, 0x0, 0x8c02140, 0x0, 0x0, 0x800820,
  0x140018900, 0x40090000, 0x180000800, 0x10004080, 0xa100, 0x10004080, 0x10004080,
  0x1000408000, 0x14001890000, 0x4009000000, 0x18000080000, 0x1000408000, 0x814000, 0x1000408000,
  0x100040800000, 0x100040800000, 0x1400189000000, 0x400110000000, 0x1800008000000, 0x100040800000, 0x81400000,
  0x8140000000, 0x4080000008, 0x4080000008, 0x18110000021, 0x11000000020, 0x10000041, 0x4080000008,
  0x408000000800, 0x814000000000, 0x408000000800, 0x408000000800, 0x1811000002100, 0x1100000002000, 0x1000000180,
  0x100000018000, 0x800000080020, 0x1400000000040, 0x800000080020, 0x800000080020, 0x1100000014041, 0x4009,
  0x400900, 0x1800008, 0x8002040, 0xa1, 0x8002040, 0x8002040, 0x1400189]

def row (r t : Bool) (z w : Fin 7) : ℕ :=
  data[(if r then 98 else 0) + (if t then 49 else 0) + 7*z.val+w.val]?.getD 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem row_bit : ∀ (r t : Bool) (z w p q : Fin 7), (row r t z w).testBit (7*p.val+q.val) = true →
    ∃ u v, Conditions r t p q u v z w := by decide +kernel

def grow (r t x y : Bool) (a b : Fin 7) : ℕ :=
  any7 fun z => any7 fun w => guarded ((near x z).testBit a.val && (near y w).testBit b.val) (row r t z w)

theorem grow_bit {r t x y : Bool} {a b p q : Fin 7}
    (hit : (grow r t x y a b).testBit (7*p.val+q.val) = true) :
    ∃ u v z w, Conditions r t p q u v z w ∧ incident x z a ∧ incident y w b := by
  simp only [grow,any7_bit,guarded_bit,Bool.and_eq_true,near_bit] at hit
  obtain ⟨z,w,⟨za,wb⟩,h⟩ := hit
  obtain ⟨u,v,h'⟩ := row_bit r t z w p q h
  exact ⟨u,v,z,w,h',za,wb⟩

def label (i j k : Fin 4) (p q a b : Fin 7) : Labels :=
  fun m => if m=i then p else if m=j then q else if m=k then a else b

def squarePair (mask : ℕ) (i j k : Fin 4) (a b : Fin 7) : ℕ :=
  any7 fun p => any7 fun q =>
    let v := label i j k p q a b
    guarded (SquareChain.has mask (v 0) (v 1) (v 2) (v 3)) (2^(7*p.val+q.val))

theorem square_meets {o : Fin 256} {i j k : Fin 4} {a b : Fin 7} {m : ℕ}
    (meet : squarePair (squareMask o.val) i j k a b &&& m ≠ 0) :
    ∃ p q c, m.testBit (7*p.val+q.val) = true ∧ Fits o.val c (label i j k p q a b) := by
  obtain ⟨n,hit⟩ := Nat.exists_testBit_of_ne_zero meet
  simp only [Nat.testBit_and,Bool.and_eq_true,squarePair,any7_bit,guarded_bit,Nat.testBit_two_pow,
    decide_eq_true_eq] at hit
  obtain ⟨⟨p,q,good,pos⟩,member⟩ := hit
  obtain ⟨c,fit⟩ := SquareGrow.square_of_hit _ _ good
  exact ⟨p,q,c,by simpa [pos] using member,fit⟩

end Seven.BetaChart
