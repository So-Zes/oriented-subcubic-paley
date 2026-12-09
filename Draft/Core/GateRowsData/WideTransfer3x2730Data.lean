module

public import Draft.Core.GatePackedTransfer
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # The fixed signed permutation at the actual coloured boundary -/

namespace Seven.GateSheet.WideTransfer3x2730

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def names : Names := ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩
def action : Transfer.Action := .reverse
def transform (v : Nat) : Nat := action.image names (stencil GateBits.models[3]! 1544).kinds (stencil GateBits.models[3]! 2730).kinds v

private def d0 (v : Nat) : Nat := v/6588344
private def d1 (v : Nat) : Nat := (v%6588344)/470596
private def d2 (v : Nat) : Nat := ((v%6588344)%470596)/9604
private def d3 (v : Nat) : Nat := (((v%6588344)%470596)%9604)/686
private def d4 (v : Nat) : Nat := ((((v%6588344)%470596)%9604)%686)/49
private def d5 (v : Nat) : Nat := (((((v%6588344)%470596)%9604)%686)%49)/1

private def flip (v : Nat) : Nat := (Transfer.reversedDigit true .tip (d0 v))*6588344+((Transfer.reversedDigit false .tip (d1 v))*470596+((Transfer.reversedDigit false .run (d2 v))*9604+((Transfer.reversedDigit false .mark (d3 v))*686+((Transfer.reversedDigit false .mark (d4 v))*49+((Transfer.reversedDigit false .run (d5 v))*1+(0))))))
private def f0 (_ : Nat) : Fin 7 := Fin.ofNat 7 0
private def l0 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d0 v)%7)
private def s0 (v : Nat) : Bool := d0 v==1
private def f1 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d1 v)%7)
private def l1 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d1 v)%7)
private def s1 (v : Nat) : Bool := decide (7 ≤ d1 v)
private def f2 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d2 v)/7)
private def l2 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d2 v)%7)
private def s2 (v : Nat) : Bool := decide (7 ≤ d2 v)
private def f3 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d3 v)%7)
private def l3 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d3 v)%7)
private def s3 (v : Nat) : Bool := decide (7 ≤ d3 v)
private def f4 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d4 v)%7)
private def l4 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d4 v)%7)
private def s4 (v : Nat) : Bool := decide (7 ≤ d4 v)
private def f5 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d5 v)/7)
private def l5 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d5 v)%7)
private def s5 (v : Nat) : Bool := decide (7 ≤ d5 v)

def rename (t : Nat) : Nat :=
  (Transfer.digit 0 .tip (s1 t) (f1 t - f1 t) (l1 t - f1 t))*6588344+((Transfer.digit 1 .tip (s0 t) (f0 t - f1 t) (l0 t - f1 t))*470596+((Transfer.digit 2 .mark (s3 t) (f3 t - f1 t) (l3 t - f1 t))*33614+((Transfer.digit 3 .run (s2 t) (f2 t - f1 t) (l2 t - f1 t))*686+((Transfer.digit 4 .run (s5 t) (f5 t - f1 t) (l5 t - f1 t))*14+((Transfer.digit 5 .mark (s4 t) (f4 t - f1 t) (l4 t - f1 t))*1+(0))))))

private theorem renamed (v : Nat) : rename v = Transfer.reindex [1,0,3,2,5,4] [.tip,.tip,.run,.mark,.mark,.run] [.tip,.tip,.mark,.run,.run,.mark] v := rfl

private theorem flipped (v : Nat) : flip v = Transfer.reversedWord [.tip,.tip,.run,.mark,.mark,.run] v := rfl

private theorem sourceKinds : (stencil GateBits.models[3]! 1544).kinds=[.tip,.tip,.run,.mark,.mark,.run] := by decide +kernel
private theorem targetKinds : (stencil GateBits.models[3]! 2730).kinds=[.tip,.tip,.mark,.run,.run,.mark] := by decide +kernel

def image (v : Nat) : Nat := rename (flip v)

theorem actual (v : Nat) : image v = transform v := by
  unfold transform
  rw [sourceKinds,targetKinds]
  exact (renamed (flip v)).trans (congrArg _ (flipped v))

end Seven.GateSheet.WideTransfer3x2730
