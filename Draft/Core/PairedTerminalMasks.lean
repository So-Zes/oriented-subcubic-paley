module

public import Draft.Core.TwoOpenBank

@[expose] public section

/-! The nine lanes of each possible terminal constraint, indexed in the same order as the states. -/

namespace Seven.TwoOpen.EndTests

open CleanWindow OneOpen

def masks : Family → Pair → ℕ := ![
  ![8460158836283035683, 5875808281858949506, 1155952309583249571, 5845679086276510210, 5873540593758511942, 1153559568461103618, 1161937672829949987, 1158559838092150146, 1878115672209654971],
  ![7043929992480739330, 2389745647395324289, 3756514053733220642, 4720056480916611142, 81632248425644804, 1162280687852650822, 725088647493899266, 158787109114137993, 1167637507828616498],
  ![4629984920050208780, 199715588556328992, 2468254347936077316, 4629984920050208780, 199715588556328992, 2468254347936077316, 4629984920050208780, 199715588556328992, 2468254347936077316],
  ![2361162205216903208, 199566325557826052, 4791841846911501320, 2361162205216903208, 199566325557826052, 4791841846911501320, 2361162205216903208, 199566325557826052, 4791841846911501320],
  ![4613236332121097260, 4612823744560367108, 7116957089494863916, 4613236332121097260, 4612823744560367108, 7116957089494863916, 4613236332121097260, 4612823744560367108, 7116957089494863916]]

private def ending (g : Family) (p j : Pair) : Mask :=
  if isE g then
    meet (neighbourhood true (arm (first j)))
      (sweep true (meet (neighbourhood true (origin g+arm (second p)))
        (neighbourhood false (origin g-arm (second j)))))
  else meet (runEnd (arm (first j)) (delta (first p)))
    (runEnd (origin g+arm (second j)) (origin g+delta (second p)))

private theorem digits : ∀ (g : Family) (p j : Pair) (x : Colour),
    (masks g p).testBit (7*j.val+x.val) = bit (ending g p j) x := by decide +kernel

private theorem bounded : ∀ (g : Family) (p : Pair), masks g p < 2^63 := by decide +kernel

private theorem projects {g : Family} {p : Pair} {w : ℕ} (occurs : w &&& masks g p ≠ 0) :
    ∃ x, bit (anyRows (List.finRange 9) (fun j => meet (TwoOpen.rowAt w j) (ending g p j))) x = true := by
  obtain ⟨n,hit⟩ := Nat.exists_testBit_of_ne_zero occurs
  rw [Nat.testBit_and,Bool.and_eq_true] at hit
  have bound : n < 63 := by
    by_contra! h
    have above : masks g p < 2^n := lt_of_lt_of_le (bounded g p) (Nat.pow_le_pow_right (by decide) h)
    rw [Nat.testBit_lt_two_pow above] at hit
    exact Bool.false_ne_true hit.2
  let j : Pair := ⟨n/7,by omega⟩
  let x : Colour := ⟨n%7,Nat.mod_lt _ (by decide)⟩
  have name : 7*j.val+x.val = n := by
    change 7*(n/7)+n%7=n
    omega
  refine ⟨x,(bit_any ..).2 ⟨j,List.mem_finRange _,bit_meet.2 ⟨?_,?_⟩⟩⟩
  · change ((w >>> (7*j.val)) % 2^7).testBit x.val = true
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true x.isLt,Bool.true_and,Nat.testBit_shiftRight,name] using hit.1
  · rw [← digits,name]
    exact hit.2

private theorem nonzero {m : Mask} {x : Colour} (seen : bit m x = true) : m.val ≠ 0 := by
  intro z
  simp [bit,z] at seen

def test (g : Family) (w : ℕ) (p : Pair) : Bool :=
  (isE g && TwoOpen.side w) || (w &&& masks g p != 0)

theorem read_test {g : Family} {w : ℕ} {p : Pair} (ok : test g w p = true) : terminal g w p := by
  by_cases e : isE g = true
  · rw [terminal,ite_eq_left e]
    intro free
    have positive : w &&& masks g p ≠ 0 := by simpa [test,e,free] using ok
    obtain ⟨x,hx⟩ := projects positive
    exact nonzero (by simpa only [ending,ite_eq_left e,eEnds] using hx)
  · rw [terminal,ite_eq_right e]
    have positive : w &&& masks g p ≠ 0 := by simpa [test,Bool.eq_false_iff.2 e] using ok
    obtain ⟨x,hx⟩ := projects positive
    exact nonzero (by simpa only [ending,ite_eq_right e,bothEnds] using hx)

end Seven.TwoOpen.EndTests
