module

public import Draft.Core.PentLimbKernel
public import Draft.Core.ThreeLimb

@[expose] public section

/-! # Reading the numerical limb words in the graph library -/

namespace Seven.ThreeLimb

private theorem near_eq : ∀ (s : Bool) (x : C), EndGate.Compute.near s x = SquareMasks.near s x := by
  decide +kernel

private theorem union_eq : EndGate.Compute.any7 = SquareMasks.any7 := rfl
private theorem guard_eq : EndGate.Compute.guarded = SquareMasks.guarded := rfl

theorem Words.two_eq (s : Nat) (a b : C) : Words.two s a b = LimbMasks.two s a b := by
  simp only [Words.two,Words.fixed,LimbMasks.two,LimbMasks.left,LimbMasks.right,SquareMasks.fixed,near_eq,
    union_eq,guard_eq]

private theorem middle_eq (lib : LimbMasks.Library) (s : Fin 128) (x b : C) :
    Words.middle s x b = lib.dense (mid s) x b := by
  rw [lib.exact_mask]
  simpa only [Words.middle,Vector.getElem_ofFn,mid] using Words.two_eq (mid s).val x b

private theorem labels_eq (lib : LimbMasks.Library) (s : Fin 128) (a b : C) :
    Words.labels s a b = labels lib s a b := by
  simp only [Words.labels,labels,Words.fixed,SquareMasks.fixed,near_eq,middle_eq lib,union_eq,guard_eq]

private theorem hub_eq : ∀ (a : C) (d : Fin 3), Words.hub a d = hub a d := by decide +kernel

theorem check_words (lib : LimbMasks.Library) (s : Fin 128) (ds ws : Array Nat) :
    Words.check s ds ws = checkRow lib s ds ws := by
  simp only [Words.check,checkRow,labels_eq lib,hub_eq,hubIdx,Words.spread,spread,low]
  rfl

end Seven.ThreeLimb
