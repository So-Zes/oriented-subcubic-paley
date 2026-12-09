module

public import Draft.Core.SquareMasks

@[expose] public section

/-!
# Paley relations along the limbs of a theta

Two exterior colours form a pair with index seven times the first plus
the second. The three path signs occupy the low three bits of the
orientation, followed by the signs from the two internal sites to the
corresponding exterior sites.
-/

namespace Seven.LimbMasks
open SquareMasks

abbrev C := Fin 7

def pair (a b : C) : ℕ := 7*a.val+b.val

def left (s : Bool) (u : C) := Slice.copies 7 127 (near s u) 7
def right (s : Bool) (u : C) := Slice.copies 7 (near s u) 127 7

private theorem near_bound : ∀ (s : Bool) (u : C), near s u < 2^7 := by decide +kernel
private theorem all7 : ∀ x : C, (127 : ℕ).testBit x.val = true := by decide +kernel

theorem left_bit (s : Bool) (u a b : C) : (left s u).testBit (pair a b) = true ↔ incident s u a := by
  rw [left,pair,Nat.mul_comm 7 a.val,Slice.copies_bit _ (by decide) b.isLt a.isLt,all7,Bool.and_true,near_bit]

theorem right_bit (s : Bool) (u a b : C) : (right s u).testBit (pair a b) = true ↔ incident s u b := by
  rw [right,pair,Nat.mul_comm 7 a.val,Slice.copies_bit _ (near_bound s u) b.isLt a.isLt,all7,Bool.true_and,near_bit]

def two (s : ℕ) (a b : C) : ℕ :=
  any7 fun x => guarded (fixed s 0 a x) (left (s.testBit 3) x &&&
    any7 fun y => guarded (fixed s 1 x y && fixed s 2 y b) (right (s.testBit 4) y))

def FitsTwo (s : ℕ) (a b p q : C) :=
  ∃ x y : C, incident (s.testBit 0) a x ∧ incident (s.testBit 1) x y ∧ incident (s.testBit 2) y b ∧
    incident (s.testBit 3) x p ∧ incident (s.testBit 4) y q

theorem two_bit (s : ℕ) (a b p q : C) : (two s a b).testBit (pair p q) = true ↔ FitsTwo s a b p q := by
  simp only [two,any7_bit,guarded_bit,Nat.testBit_and,Bool.and_eq_true,fixed,near_bit,left_bit,right_bit,FitsTwo]
  constructor
  · rintro ⟨x,ax,xp,y,⟨xy,yb⟩,yq⟩
    exact ⟨x,y,ax,xy,yb,xp,yq⟩
  · rintro ⟨x,y,ax,xy,yb,xp,yq⟩
    exact ⟨x,ax,xp,y,⟨xy,yb⟩,yq⟩

def one (s : ℕ) (a b p : C) : Bool :=
  (List.finRange 7).any fun x => fixed s 0 a x && fixed s 1 x b && fixed s 2 x p

theorem one_ok (s : ℕ) (a b p : C) : one s a b p = true ↔
    ∃ x : C, incident (s.testBit 0) a x ∧ incident (s.testBit 1) x b ∧ incident (s.testBit 2) x p := by
  simp only [one,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,fixed,near_bit]
  exact exists_congr fun _ => and_assoc

def scatter (m : ℕ) := Slice.copies 49 1 m 49

private theorem copies_scaled (w u D : ℕ) (n : ℕ) : Slice.copies w 1 D n * u = Slice.copies w u D n := by
  induction n with
  | zero => simp [Slice.copies]
  | succ n ih =>
    rw [Slice.copies_succ,Slice.copies_succ]
    cases D.testBit n <;> simp [add_mul,ih]

theorem rectangle (m n : ℕ) (small : n < 2^49) (i j : Fin 49) :
    (scatter m * n).testBit (i.val*49+j.val) = (m.testBit i.val && n.testBit j.val) := by
  rw [scatter,copies_scaled,Slice.copies_bit m small j.isLt i.isLt]

theorem rectangle_lt (m n : ℕ) (small : n < 2^49) : scatter m * n < 2^2401 := by
  rw [scatter,copies_scaled]
  simpa only [show (49 : ℕ)*49 = 2401 by decide] using Slice.copies_lt m small 49

def pairFin (a b : C) : Fin 49 := ⟨pair a b,by unfold pair; omega⟩


/-- Dense and scattered masks are checked once per limb orientation and
pair of hub colours. Downstream rectangle products use the literal data. -/
def goodRow (dense scattered : Array ℕ) (s : Fin 32) (a b : C) : Bool :=
  let d := dense[pair a b]?.getD 0
  d == two s.val a b && decide (d < 2^49) && scattered[pair a b]?.getD 0 == scatter d

def checkRow (dense scattered : Array ℕ) (s : Fin 32) : Bool :=
  (List.finRange 7).all fun a => (List.finRange 7).all fun b => goodRow dense scattered s a b

structure Library where
  dense : Fin 32 → C → C → ℕ
  scattered : Fin 32 → C → C → ℕ
  exact_mask : ∀ s a b, dense s a b = two s.val a b
  bounded : ∀ s a b, dense s a b < 2^49
  paired : ∀ s a b, scattered s a b = scatter (dense s a b)

def library_of_rows (d e : Fin 32 → Array ℕ) (checks : ∀ s, checkRow (d s) (e s) s = true) : Library := by
  have spec (s : Fin 32) (a b : C) :
      (d s)[pair a b]?.getD 0 = two s.val a b ∧ (d s)[pair a b]?.getD 0 < 2^49 ∧
      (e s)[pair a b]?.getD 0 = scatter ((d s)[pair a b]?.getD 0) := by
    have ok := List.all_eq_true.1 (List.all_eq_true.1 (checks s) a (List.mem_finRange _)) b (List.mem_finRange _)
    simpa only [goodRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] using ok
  exact ⟨fun s a b => (d s)[pair a b]?.getD 0,fun s a b => (e s)[pair a b]?.getD 0,
    fun s a b => (spec s a b).1,fun s a b => (spec s a b).2.1,fun s a b => (spec s a b).2.2⟩

end Seven.LimbMasks
