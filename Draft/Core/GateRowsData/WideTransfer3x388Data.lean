module

public import Draft.Core.GatePackedTransfer
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # The fixed signed permutation at the actual coloured boundary -/

namespace Seven.GateSheet.WideTransfer3x388

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def names : Names := ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩
def action : Transfer.Action := .restore ⟨2,5,3,1⟩
def transform (v : Nat) : Nat := action.image names (stencil GateBits.models[10]! 1075).kinds (stencil GateBits.models[3]! 388).kinds v

private def d0 (v : Nat) : Nat := v/26353376
private def d1 (v : Nat) : Nat := (v%26353376)/1882384
private def d2 (v : Nat) : Nat := ((v%26353376)%1882384)/134456
private def d3 (v : Nat) : Nat := (((v%26353376)%1882384)%134456)/2744
private def d4 (v : Nat) : Nat := ((((v%26353376)%1882384)%134456)%2744)/196
private def d5 (v : Nat) : Nat := (((((v%26353376)%1882384)%134456)%2744)%196)/14
private def d6 (v : Nat) : Nat := ((((((v%26353376)%1882384)%134456)%2744)%196)%14)/1

private def flip (v : Nat) : Nat := (Transfer.reversedDigit true .tip (d0 v))*26353376+((Transfer.reversedDigit false .mark (d1 v))*1882384+((Transfer.reversedDigit false .mark (d2 v))*134456+((Transfer.reversedDigit false .run (d3 v))*2744+((Transfer.reversedDigit false .mark (d4 v))*196+((Transfer.reversedDigit false .mark (d5 v))*14+((Transfer.reversedDigit false .mark (d6 v))*1+(0)))))))
private def f0 (_ : Nat) : Fin 7 := Fin.ofNat 7 0
private def l0 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d0 v)%7)
private def s0 (v : Nat) : Bool := d0 v==1
private def f1 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d1 v)%7)
private def l1 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d1 v)%7)
private def s1 (v : Nat) : Bool := decide (7 ≤ d1 v)
private def f2 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d2 v)%7)
private def l2 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d2 v)%7)
private def s2 (v : Nat) : Bool := decide (7 ≤ d2 v)
private def f3 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d3 v)/7)
private def l3 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d3 v)%7)
private def s3 (v : Nat) : Bool := decide (7 ≤ d3 v)
private def f4 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d4 v)%7)
private def l4 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d4 v)%7)
private def s4 (v : Nat) : Bool := decide (7 ≤ d4 v)
private def f5 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d5 v)%7)
private def l5 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d5 v)%7)
private def s5 (v : Nat) : Bool := decide (7 ≤ d5 v)
private def f6 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d6 v)%7)
private def l6 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d6 v)%7)
private def s6 (v : Nat) : Bool := decide (7 ≤ d6 v)

def rename (t : Nat) : Nat :=
  (Transfer.digit 0 .tip (s0 t) (f0 t - f0 t) (l0 t - f0 t))*26353376+((Transfer.digit 1 .tip (s4 t) (f4 t - f0 t) (l4 t - f0 t))*1882384+((Transfer.digit 2 .mark (s2 t) (f2 t - f0 t) (l2 t - f0 t))*134456+((Transfer.digit 3 .mark (s1 t) (f1 t - f0 t) (l1 t - f0 t))*9604+((Transfer.digit 4 .run (s3 t) (f3 t - f0 t) (l3 t - f0 t))*196+((Transfer.digit 5 .mark (s6 t) (f6 t - f0 t) (l6 t - f0 t))*14+((Transfer.digit 6 .mark (s5 t) (f5 t - f0 t) (l5 t - f0 t))*1+(0)))))))

private theorem renamed (v : Nat) : rename v = Transfer.reindex [0,4,2,1,3,6,5] [.tip,.mark,.mark,.run,.mark,.mark,.mark] [.tip,.tip,.mark,.mark,.run,.mark,.mark] v := rfl

private theorem flipped (v : Nat) : flip v = Transfer.reversedWord [.tip,.mark,.mark,.run,.mark,.mark,.mark] v := rfl

private theorem sourceKinds : (stencil GateBits.models[10]! 1075).kinds=[.tip,.mark,.mark,.run,.mark,.mark,.mark] := by decide +kernel
private theorem targetKinds : (stencil GateBits.models[3]! 388).kinds=[.tip,.tip,.mark,.mark,.run,.mark,.mark] := by decide +kernel

def image (v : Nat) : Nat := rename (flip v)

private theorem oppositeKinds : (stencil GateBits.models[1]! 1075).kinds=[.tip,.mark,.mark,.run,.mark,.mark,.mark] := by decide +kernel

theorem actual (v : Nat) : image v = transform (Transfer.reversedWord (stencil GateBits.models[1]! 1075).kinds v) := by
  unfold transform
  rw [sourceKinds,targetKinds,oppositeKinds]
  exact (renamed (flip v)).trans (congrArg _ (flipped v))

end Seven.GateSheet.WideTransfer3x388
