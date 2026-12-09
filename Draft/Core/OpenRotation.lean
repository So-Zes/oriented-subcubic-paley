module

public import Draft.Core.OpenRotationData
public import Draft.Core.OpenRowRules

@[expose] public section

/-! # Keeping the surviving A front when a two-arm normalization changes scale -/

namespace Seven.OneOpen.Rotations

open Finset CleanWindow PathWord

def doubleBits (m : Mask) : ℕ :=
  m.val%2 + m.val/2%2*4 + m.val/4%2*16 + m.val/8%2*64 + m.val/16%2*2 + m.val/32%2*8 + m.val/64%2*32

private theorem bits : ∀ (m : Mask) (x : PathWord.Colour),
    (doubleBits m).testBit (2*x : PathWord.Colour).val=bit m x := by decide +kernel

def test (i : Index) : Bool :=
  let before := record i
  let after := record (target i)
  (side after == side before) && (previous after == previous before) &&
    (List.finRange 3).all fun j => (rowAt after (j+1)).val == doubleBits (rowAt before j)

set_option maxHeartbeats 0 in
private theorem verified : ∀ i, test i=true := by decide +kernel

private theorem doubles (i : Index) : side (record (target i))=side (record i) ∧
    previous (record (target i))=previous (record i) ∧ ∀ j x,
    bit (rowAt (record (target i)) (j+1)) (2*x)=bit (rowAt (record i) j) x := by
  obtain ⟨control,rows⟩ := Bool.and_eq_true_iff.1 (verified i)
  obtain ⟨t,p⟩ := Bool.and_eq_true_iff.1 control
  refine ⟨beq_iff_eq.1 t,beq_iff_eq.1 p,?_⟩
  intro j x
  have eq := beq_iff_eq.1 (List.all_eq_true.1 rows j (List.mem_finRange j))
  change (rowAt (record (target i)) (j+1)).val.testBit (2*x : PathWord.Colour).val = bit (rowAt (record i) j) x
  rw [eq,bits]

private theorem all_pairs : ∀ (j : Slot) (x : PathWord.Colour), ∃ a b, j=a+1 ∧ x=2*b := by decide +kernel

theorem twice {t p : Bool} {U V : Front} (live : CoveredAt record t p U)
    (carried : ∀ j, ∀ x ∈ U j, 2*x ∈ V (j+1)) : CoveredAt record t p V := by
  obtain ⟨i,t0,p0,old⟩ := live
  obtain ⟨sg,flag,rows⟩ := doubles i
  refine ⟨target i,sg.trans t0,fun h => p0 (flag ▸ h),?_⟩
  intro j x h
  obtain ⟨a,b,rfl,rfl⟩ := all_pairs j x
  exact carried a b (old a b ((rows a b) ▸ h))

private theorem arithmetic : (∀ j : Slot, j+0=j ∧ j+1+1=j+2) ∧
    (∀ x : PathWord.Colour, arm 0*x=x ∧ arm 1*x=2*x ∧ arm 2*x=2*(2*x)) := by decide +kernel

private theorem slot_cases : ∀ j : Slot, j=0 ∨ j=1 ∨ j=2 := by decide +kernel

theorem scale {t p : Bool} {U V : Front} (live : CoveredAt record t p U) (g : Slot)
    (carried : ∀ j, ∀ x ∈ U j, arm g*x ∈ V (j+g)) : CoveredAt record t p V := by
  classical
  rcases slot_cases g with rfl | rfl | rfl
  · obtain ⟨i,sg,flag,read⟩ := live
    exact ⟨i,sg,flag,fun j x h => by simpa only [(arithmetic.1 j).1,(arithmetic.2 x).1] using carried j x (read j x h)⟩
  · exact twice live (fun j x h => by simpa only [(arithmetic.2 x).2.1] using carried j x h)
  · let B : Front := fun j => univ.filter fun x => ∃ a, ∃ b ∈ U a, j=a+1 ∧ x=2*b
    have middle : CoveredAt record t p B := twice live (fun j x h => mem_filter.2 ⟨mem_univ _,j,x,h,rfl,rfl⟩)
    apply twice middle
    intro j x hx
    obtain ⟨a,b,hb,rfl,rfl⟩ := (mem_filter.1 hx).2
    simpa only [(arithmetic.1 a).2,(arithmetic.2 b).2.2] using carried a b hb

end Seven.OneOpen.Rotations
