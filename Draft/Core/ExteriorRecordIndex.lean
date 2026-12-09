module

public import Draft.Core.ExteriorKeyBlocks0
public import Draft.Core.ExteriorKeyBlocks1
public import Draft.Core.ExteriorKeyBlocks2
public import Draft.Core.ExteriorKeyBlocks3

@[expose] public section

/-! Recovering a certified numerical row from the checked mask dictionary. -/

namespace Seven.Bounded

set_option maxRecDepth 9000
set_option maxHeartbeats 0

private def get (n : Nat) : Nat → Option Entry
  | 0 => block0[n]?
  | 1 => block1[n]?
  | 2 => block2[n]?
  | 3 => block3[n]?
  | 4 => block4[n]?
  | 5 => block5[n]?
  | 6 => block6[n]?
  | 7 => block7[n]?
  | 8 => block8[n]?
  | 9 => block9[n]?
  | 10 => block10[n]?
  | 11 => block11[n]?
  | 12 => block12[n]?
  | 13 => block13[n]?
  | 14 => block14[n]?
  | 15 => block15[n]?
  | 16 => block16[n]?
  | 17 => block17[n]?
  | 18 => block18[n]?
  | 19 => block19[n]?
  | 20 => block20[n]?
  | 21 => block21[n]?
  | 22 => block22[n]?
  | 23 => block23[n]?
  | 24 => block24[n]?
  | 25 => block25[n]?
  | 26 => block26[n]?
  | 27 => block27[n]?
  | 28 => block28[n]?
  | 29 => block29[n]?
  | 30 => block30[n]?
  | _ => none

private theorem get_checked {n k : Nat} {r : Entry} (hit : get n k=some r) : r.HasChecks := by
  unfold get at hit
  split at hit
  · exact block0_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block1_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block2_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block3_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block4_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block5_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block6_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block7_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block8_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block9_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block10_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block11_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block12_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block13_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block14_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block15_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block16_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block17_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block18_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block19_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block20_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block21_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block22_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block23_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block24_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block25_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block26_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block27_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block28_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block29_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · exact block30_checked r (List.mem_iff_getElem?.2 ⟨_,hit⟩)
  · contradiction

private theorem record_key : ∀ (k : Nat), k < 31 → ∀ q : Fin 96,
    (get q.val k).map Entry.mask = keyAt (96*k+q.val)
  | 0, _, q => block0_keyAt q
  | 1, _, q => block1_keyAt q
  | 2, _, q => block2_keyAt q
  | 3, _, q => block3_keyAt q
  | 4, _, q => block4_keyAt q
  | 5, _, q => block5_keyAt q
  | 6, _, q => block6_keyAt q
  | 7, _, q => block7_keyAt q
  | 8, _, q => block8_keyAt q
  | 9, _, q => block9_keyAt q
  | 10, _, q => block10_keyAt q
  | 11, _, q => block11_keyAt q
  | 12, _, q => block12_keyAt q
  | 13, _, q => block13_keyAt q
  | 14, _, q => block14_keyAt q
  | 15, _, q => block15_keyAt q
  | 16, _, q => block16_keyAt q
  | 17, _, q => block17_keyAt q
  | 18, _, q => block18_keyAt q
  | 19, _, q => block19_keyAt q
  | 20, _, q => block20_keyAt q
  | 21, _, q => block21_keyAt q
  | 22, _, q => block22_keyAt q
  | 23, _, q => block23_keyAt q
  | 24, _, q => block24_keyAt q
  | 25, _, q => block25_keyAt q
  | 26, _, q => block26_keyAt q
  | 27, _, q => block27_keyAt q
  | 28, _, q => block28_keyAt q
  | 29, _, q => block29_keyAt q
  | 30, _, q => block30_keyAt q
  | _ + 31, h, _ => by omega

theorem from_record_checked {m : Nat} (h : recorded m=true) : ∃ r : Entry, r.HasChecks ∧ m=r.mask := by
  let n := lookupIndex m
  obtain ⟨v,hit,same⟩ := (Option.any_eq_true (fun a => a == m) (keyAt n)).1 h
  have sameMask : v=m := beq_iff_eq.mp same
  have bound := key_bound hit
  let k : Fin 31 := ⟨n/96,(Nat.div_lt_iff_lt_mul (by decide +kernel)).2
    (Nat.lt_of_lt_of_le bound (by decide +kernel))⟩
  let q : Fin 96 := ⟨n%96,Nat.mod_lt _ (by decide +kernel)⟩
  have eq := record_key k.val k.isLt q
  have idx : 96*k.val+q.val=n := Nat.div_add_mod ..
  rw [idx,hit] at eq
  obtain ⟨r,found,mask⟩ := Option.map_eq_some_iff.1 eq
  exact ⟨r,get_checked found,(mask.trans sameMask).symm⟩

end Seven.Bounded
