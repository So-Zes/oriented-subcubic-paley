module

public import Draft.Core.GateStarProfiles

@[expose] public section

/-! # A common triple gives colours on all six vertices of a biclique -/

namespace Seven.GateStar

open GateTable

private theorem mask_bounds :
    (∀ x y : Fin 7, marks[7*x.val+y.val]! < 2^14) ∧ (∀ x y : Fin 7, runs[7*x.val+y.val]! < 2^49) := by
  decide +kernel

private theorem labels_bound (tag i d : Nat) (ci : i < 7) (cd : d < 7) :
    labels tag i d < 2^(states tag false) := by
  let x := if tag < 3 then d else i
  let y := if tag < 3 then i else d
  have hx : x < 7 := by dsimp [x]; split <;> assumption
  have hy : y < 7 := by dsimp [y]; split <;> assumption
  have one := mask_bounds.1 ⟨x,hx⟩ ⟨y,hy⟩
  have two := mask_bounds.2 ⟨x,hx⟩ ⟨y,hy⟩
  have range := Nat.mod_lt tag (by decide : 0 < 3)
  rcases (show tag%3=0 ∨ tag%3=1 ∨ tag%3=2 by omega) with eq | eq | eq
  · simp only [labels,states,eq]
    change (Slice.arcT.testBit (7*x+y)).toNat < 2
    cases (Slice.arcT.testBit (7*x+y)) <;> decide
  · simpa only [labels,states,eq,Bool.false_eq_true,ite_false] using one
  · simpa only [labels,states,eq,Bool.false_eq_true,ite_false] using two

theorem view_read (s : Shape) (w h : Nat) (within : w < Slice.size (s.bases false))
    (hub : h < 343) (hit : (s.view h).testBit w=true) : ∃ i < 7, s.Local false w h i := by
  obtain ⟨i,hi,present⟩ := (fold_witness ..).1 hit
  have small := List.mem_range.1 hi
  let x := states s.a false
  let y := states s.b false
  let z := states s.c false
  let ds := fetch [x,y,z] w
  let u := fetch [7,7,7] h
  let m0 := labels s.a i (u 0)
  let m1 := labels s.b i (u 1)
  let m2 := labels s.c i (u 2)
  have whole : w < Slice.size [x,y,z] := within
  have hh : h < Slice.size [7,7,7] := hub
  have du : u 2 < 7 := fetch_ok hh 2 (by decide)
  have dx : ds 0 < x := fetch_ok whole 0 (by change 0 < 3; decide)
  have dy : ds 1 < y := fetch_ok whole 1 (by change 1 < 3; decide)
  have dz : ds 2 < z := fetch_ok whole 2 (by change 2 < 3; decide)
  have numer : w=ds 0*(y*z)+(ds 1*z+ds 2) := by
    have eq := (encode_fetch whole).symm
    change w=ds 0*(y*(z*1))+(ds 1*(z*1)+(ds 2*1+0)) at eq
    simpa only [Nat.mul_one,Nat.add_zero] using eq
  have tailSmall : ds 1*z+ds 2 < y*z := by
    have le := Nat.mul_le_mul_right z dy
    rw [Nat.succ_mul] at le
    omega
  have lastFit : m2 < 2^z := labels_bound _ _ _ small du
  change (Slice.copies (y*z) (Slice.copies z m2 m1 y) m0 x).testBit w=true at present
  have outside := Slice.copies_bit m0 (Slice.copies_lt m1 lastFit y) tailSmall dx
  rw [←numer] at outside
  have part := Bool.and_eq_true_iff.1 (outside.symm.trans present)
  have next := Slice.copies_bit m1 lastFit dz dy
  have rest := Bool.and_eq_true_iff.1 (next.symm.trans part.2)
  refine ⟨i,small,?_,?_,?_⟩
  · exact part.1
  · exact rest.1
  · exact rest.2

/-- The three independent choices colour the private sites simultaneously
and agree on the labels of all shared sites. -/
theorem six_labels {a b c : Shape} {fuel : Nat} (done : verify a b c fuel=true) {x y w : Nat}
    (hx : x < Slice.size (a.bases true)) (hy : y < Slice.size (b.bases false)) (hw : w < Slice.size (c.bases false)) :
    ∃ h < 343, (∃ i < 7, a.Local true x h i) ∧ (∃ i < 7, b.Local false y h i) ∧ ∃ i < 7, c.Local false w h i := by
  obtain ⟨h,limit,one,two,three⟩ := verify_meets done hx hy hw
  exact ⟨h,limit,profile_read a true x h hx limit one,profile_read b false y h hy limit two,view_read c w h hw limit three⟩

end Seven.GateStar
