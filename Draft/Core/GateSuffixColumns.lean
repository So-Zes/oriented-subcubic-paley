module

public import Draft.Core.GateBits
public import Draft.Core.GateMixedDigits

@[expose] public section

/-! # Intersecting the individual digit columns of a boundary suffix -/

namespace Seven.GateBits

private def permitted (w j : Nat) : List Cell → (Nat → Nat) → Bool
  | [], _ => true
  | c::cs, d => (c.allowed none j w).testBit (d 0) && permitted w (j+1) cs (fun i => d (i+1))

def suffixColumns (rad : List Nat) (w j pos : Nat) : List Cell → Nat
  | [] => Slice.ones rad
  | c::cs => Slice.dig rad pos (c.allowed none j w) &&& suffixColumns rad w (j+1) (pos+1) cs

private theorem suffix_bound (w j : Nat) (cs : List Cell) : rectangle none w j cs < 2^Slice.size (bases none j cs) := by
  induction cs generalizing j with
  | nil => exact (by decide : 1 < 2^1)
  | cons c cs ih => exact Slice.copies_lt _ (ih (j+1)) _

private theorem column_bound (rad : List Nat) (w j pos : Nat) (cs : List Cell) :
    suffixColumns rad w j pos cs < 2^Slice.size rad := by
  cases cs with
  | nil => exact Slice.ones_lt _
  | cons c cs => exact Nat.lt_of_le_of_lt Nat.and_le_left (Slice.dig_lt rad pos _)

private theorem suffix_bit (w j : Nat) (cs : List Cell) (d : Nat → Nat) (ok : Slice.Ok (bases none j cs) d) :
    (rectangle none w j cs).testBit (Slice.enc (bases none j cs) d)=permitted w j cs d := by
  induction cs generalizing j d with
  | nil => exact (by decide : (1 : Nat).testBit 0=true)
  | cons c cs ih =>
    rw [bases,Slice.enc,rectangle,Slice.copies_bit _ (suffix_bound ..) (Slice.enc_lt ok.tail) ok.head]
    exact congrArg ((c.allowed none j w).testBit (d 0) && ·) (ih (j+1) _ ok.tail)

private theorem column_bit (rad : List Nat) (w j pos : Nat) (cs : List Cell) (d : Nat → Nat)
    (ok : Slice.Ok rad d) (room : pos+cs.length ≤ rad.length) :
    (suffixColumns rad w j pos cs).testBit (Slice.enc rad d)=permitted w j cs (fun i => d (pos+i)) := by
  induction cs generalizing j pos with
  | nil => exact Slice.ones_bit ok
  | cons c cs ih =>
    have head : pos < rad.length := by simp only [List.length_cons] at room; omega
    have rest : pos+1+cs.length ≤ rad.length := by simp only [List.length_cons] at room; omega
    rw [suffixColumns,Nat.testBit_and,Slice.dig_bit _ ok head,ih (j+1) (pos+1) rest,permitted,Nat.add_zero]
    congr 1
    congr 1
    funext i
    rw [show pos+1+i=pos+(i+1) by omega]

private theorem bases_length (j : Nat) (cs : List Cell) : (bases none j cs).length=cs.length := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih => exact congrArg Nat.succ (ih (j+1))

theorem suffixColumns_eq (w j : Nat) (cs : List Cell) :
    suffixColumns (bases none j cs) w j 0 cs=rectangle none w j cs := by
  let rad := bases none j cs
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < Slice.size rad
  · have room : 0+cs.length ≤ rad.length := by simp [rad,bases_length]
    have valid := GateTable.fetch_ok inside
    have name := GateTable.encode_fetch inside
    rw [←name,column_bit rad w j 0 cs _ valid room,suffix_bit _ _ _ _ valid]
    simp only [Nat.zero_add]
  · have enough : 2^Slice.size rad ≤ 2^i := Nat.pow_le_pow_of_le (by decide) (Nat.le_of_not_gt inside)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (column_bound rad w j 0 cs) enough),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (suffix_bound w j cs) enough)]

end Seven.GateBits
