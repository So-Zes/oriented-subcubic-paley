module

public import Draft.Core.GateStarMeeting
public import Draft.Core.GateMixedDigits

@[expose] public section

/-! # Reading one star from the projected set of its hub labels -/

namespace Seven.GateStar

open GateTable

theorem fold_witness (xs : List Nat) (part : Nat → Nat) (i : Nat) :
    ((xs.foldr (fun k a => a ||| part k) 0).testBit i=true) ↔ ∃ k ∈ xs, (part k).testBit i=true := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih,or_comm]

private theorem selected_bit (xs : List Nat) (p : Nat → Bool) (h : Nat) :
    ((xs.foldr (fun x acc => if p x then (1 <<< x) ||| acc else acc) 0).testBit h=true) ↔ h ∈ xs ∧ p h=true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons,List.mem_cons]
    by_cases take : p x=true
    · have bit : ((1 : Nat) <<< x).testBit h=decide (x=h) := by rw [Nat.one_shiftLeft,Nat.testBit_two_pow]
      rw [ite_eq_left take,Nat.testBit_or,Bool.or_eq_true,bit,decide_eq_true_eq,ih]
      by_cases same : x=h
      · subst x; simp [take]
      · simp [same,Ne.symm same]
    · rw [ite_eq_right take,ih]
      by_cases same : x=h
      · subst x; simp [take]
      · simp [Ne.symm same]

theorem lane_read (tag d i h : Nat) (hh : h < 7) : (lane tag d i).testBit h=true ↔ (labels tag i h).testBit d=true := by
  rw [lane,selected_bit]
  simp [hh]

private theorem column_read {j tag d i h : Nat} {normal : Bool} (hj : j < 3) (hd : d < states tag normal)
    (hi : i < 7) (hh : h < 343) :
    ((columns j tag normal)[7*d+i]!).testBit h=true ↔
    (labels tag i (fetch [7,7,7] h j)).testBit (stretch tag d normal)=true := by
  have slot : 7*d+i < 7*states tag normal := by omega
  have raw : h < Slice.size [7,7,7] := hh
  have proper : j < [7,7,7].length := hj
  have dig := Slice.dig_bit (lane tag (stretch tag d normal) i) (fetch_ok raw) proper
  rw [encode_fetch raw] at dig
  have x : fetch [7,7,7] h j < 7 := by
    have ss := fetch_ok raw j proper
    have js : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases js with rfl | rfl | rfl <;> exact ss
  rw [columns,getElem!_pos (((List.range (7*states tag normal)).map fun n => Slice.dig [7,7,7] j (lane tag (stretch tag (n/7) normal) (n%7))).toArray) (7*d+i) (by simpa using slot),List.getElem_toArray,List.getElem_map,List.getElem_range]
  rw [show (7*d+i)/7=d by omega,show (7*d+i)%7=i by omega,dig]
  exact lane_read _ _ _ _ x

def Shape.Local (s : Shape) (normal : Bool) (w h i : Nat) : Prop :=
  let rad := s.bases normal
  (labels s.a i (fetch [7,7,7] h 0)).testBit (stretch s.a (fetch rad w 0) normal)=true ∧
  (labels s.b i (fetch [7,7,7] h 1)).testBit (stretch s.b (fetch rad w 1) (normal && (s.a%3==0)))=true ∧
  (labels s.c i (fetch [7,7,7] h 2)).testBit (stretch s.c (fetch rad w 2) (normal && (s.a%3==0) && (s.b%3==0)))=true

theorem profile_read (s : Shape) (normal : Bool) (w h : Nat) (within : w < Slice.size (s.bases normal))
    (hub : h < 343) (hit : ((s.axes normal).profile (s.bases normal) w).testBit h=true) :
    ∃ i < 7, s.Local normal w h i := by
  obtain ⟨i,hi,present⟩ := (fold_witness ..).1 hit
  have small := List.mem_range.1 hi
  rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true] at present
  have ds := fetch_ok within
  refine ⟨i,small,?_,?_,?_⟩
  · exact (column_read (by decide : 0 < 3) (ds 0 (by simp [Shape.bases])) small hub).1 present.1.1
  · exact (column_read (by decide : 1 < 3) (ds 1 (by simp [Shape.bases])) small hub).1 present.1.2
  · exact (column_read (by decide : 2 < 3) (ds 2 (by simp [Shape.bases])) small hub).1 present.2

end Seven.GateStar
