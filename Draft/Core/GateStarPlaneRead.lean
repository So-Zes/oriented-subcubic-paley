module

public import Draft.Core.GateStarPlanes
public import Draft.Core.GateStarProfiles

@[expose] public section

/-! # Soundness of the factored hub-colour projections -/

namespace Seven.GateStar

open GateTable

theorem copies_mul (w v d k : Nat) : Slice.copies w v d k = v*Slice.copies w 1 d k := by
  induction k with
  | zero => simp [Slice.copies]
  | succ k ih =>
    rw [Slice.copies_succ,Slice.copies_succ,ih,Nat.mul_add]
    cases d.testBit k <;> simp [Nat.mul_comm]

theorem squeeze_bit (tag : Nat) (normal : Bool) (bits d : Nat) (hd : d < states tag normal) :
    (squeeze tag normal bits).testBit d=bits.testBit (stretch tag d normal) := by
  cases normal with
  | false => rfl
  | true =>
    have range := Nat.mod_lt tag (by decide : 0 < 3)
    rcases (show tag%3=0 ∨ tag%3=1 ∨ tag%3=2 by omega) with eq | eq | eq
    · simp [squeeze,stretch,eq]
    · have small : d < 2 := by simpa [states,eq] using hd
      rcases (show d=0 ∨ d=1 by omega) with rfl | rfl
      · simp [squeeze,stretch,eq]
      · have lo : (bits%2).testBit 1=false := Nat.testBit_lt_two_pow (Nat.mod_lt _ (by decide : 0 < 2))
        have two : (2 : Nat).testBit 1=true := by decide
        simp [squeeze,stretch,eq,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,lo,two]
    · have small : d < 7 := by simpa [states,eq] using hd
      change (squeeze tag true bits).testBit d=_
      simp only [squeeze,Bool.not_true,Bool.false_eq_true,ite_false,eq,Nat.testBit_and,stretch]
      rw [show 127=2^7-1 by decide,Nat.testBit_two_pow_sub_one]
      simp [small]

theorem Projection.read {p : Projection} {s : Shape} {normal : Bool} (matchIt : p.Matches s normal)
    {h w : Nat} (hh : h < 343) (within : w < Slice.size (s.bases normal))
    (live : (p.view h).testBit w=true) : ∃ i < 7, s.Local normal w h i := by
  obtain ⟨i,inside,raw⟩ := (fold_witness ..).1 live
  have hi := List.mem_range.1 inside
  let X := states s.a normal
  let Y := states s.b (s.middleNormal normal)
  let Z := states s.c (s.lastNormal normal)
  let rad := [X,Y,Z]
  let D := fetch rad w
  let U := fetch [7,7,7] h
  have hub : h < Slice.size [7,7,7] := hh
  have ua : U 0 < 7 := fetch_ok hub 0 (by decide)
  have ub : U 1 < 7 := fetch_ok hub 1 (by decide)
  have uc : U 2 < 7 := fetch_ok hub 2 (by decide)
  have whole : w < Slice.size rad := within
  have dx : D 0 < X := fetch_ok whole 0 (by change 0 < 3; decide)
  have dy : D 1 < Y := fetch_ok whole 1 (by change 1 < 3; decide)
  have dz : D 2 < Z := fetch_ok whole 2 (by change 2 < 3; decide)
  have index : w=D 0*(Y*Z)+(D 1*Z+D 2) := by
    have eq := (encode_fetch whole).symm
    change w=D 0*(Y*(Z*1))+(D 1*(Z*1)+(D 2*1+0)) at eq
    simpa only [Nat.mul_one,Nat.add_zero] using eq
  have tail : D 1*Z+D 2 < Y*Z := by
    have order := Nat.mul_le_mul_right Z dy
    rw [Nat.succ_mul] at order
    omega
  let ca := squeeze s.a normal (labels s.a i (U 0))
  let cb := squeeze s.b (s.middleNormal normal) (labels s.b i (U 1))
  let cc := squeeze s.c (s.lastNormal normal) (labels s.c i (U 2))
  let unit := Slice.copies 1 1 cc Z
  let m := Slice.copies Z unit cb Y
  have a := matchIt.1 ⟨i,hi⟩ ⟨U 0,ua⟩
  have b := matchIt.2.1 ⟨i,hi⟩ ⟨U 1,ub⟩
  have c := matchIt.2.2 ⟨i,hi⟩ ⟨U 2,uc⟩
  change (p.first[7*i+U 0]! * p.second[7*i+U 1]! * p.last[7*i+U 2]!).testBit w=true at raw
  change p.first[7*i+U 0]! = Slice.copies (Y*Z) 1 ca X at a
  change p.second[7*i+U 1]! = Slice.copies Z 1 cb Y at b
  change p.last[7*i+U 2]! = unit at c
  rw [a,b,c] at raw
  have blocks : Slice.copies (Y*Z) m ca X = Slice.copies (Y*Z) 1 ca X * Slice.copies Z 1 cb Y * unit := by
    rw [copies_mul (Y*Z) m ca X,show m=unit * Slice.copies Z 1 cb Y from copies_mul ..]
    ac_rfl
  rw [←blocks,index] at raw
  have lastSize : unit < 2^Z := by simpa only [unit,Nat.mul_one] using Slice.copies_lt cc (by decide : 1 < 2^1) Z
  rw [Slice.copies_bit ca (Slice.copies_lt cb lastSize Y) tail dx,Bool.and_eq_true] at raw
  have next := raw.2
  rw [Slice.copies_bit cb lastSize dz dy,Bool.and_eq_true] at next
  have bottom := Slice.copies_bit cc (by decide : 1 < 2^1) (by decide : 0 < 1) dz
  have endBit : unit.testBit (D 2)=cc.testBit (D 2) := by
    simpa only [unit,Nat.mul_one,Nat.add_zero,Nat.testBit_one_zero,Bool.and_true] using bottom
  have read := endBit.symm.trans next.2
  exact ⟨i,hi,(squeeze_bit _ _ _ _ dx) ▸ raw.1,(squeeze_bit _ _ _ _ dy) ▸ next.1,(squeeze_bit _ _ _ _ dz) ▸ read⟩

end Seven.GateStar
