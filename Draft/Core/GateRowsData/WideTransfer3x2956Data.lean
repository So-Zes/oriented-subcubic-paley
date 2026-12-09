module

public import Draft.Core.GatePackedTransfer
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # The fixed signed permutation at the actual coloured boundary -/

namespace Seven.GateSheet.WideTransfer3x2956

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def names : Names := ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6,7],[1,4,5,2,3,0,6,7]⟩
def action : Transfer.Action := .restore ⟨0,4,1,0⟩
def transform (v : Nat) : Nat := action.image names (stencil GateBits.models[1]! 1093).kinds (stencil GateBits.models[3]! 2956).kinds v

private def d0 (v : Nat) : Nat := v/105413504
private def d1 (v : Nat) : Nat := (v%105413504)/7529536
private def d2 (v : Nat) : Nat := ((v%105413504)%7529536)/537824
private def d3 (v : Nat) : Nat := (((v%105413504)%7529536)%537824)/38416
private def d4 (v : Nat) : Nat := ((((v%105413504)%7529536)%537824)%38416)/2744
private def d5 (v : Nat) : Nat := (((((v%105413504)%7529536)%537824)%38416)%2744)/196
private def d6 (v : Nat) : Nat := ((((((v%105413504)%7529536)%537824)%38416)%2744)%196)/14
private def d7 (v : Nat) : Nat := (((((((v%105413504)%7529536)%537824)%38416)%2744)%196)%14)/1
private def f0 (_ : Nat) : Fin 7 := Fin.ofNat 7 0
private def l0 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d0 v)%7)
private def s0 (v : Nat) : Bool := d0 v==1
private def f1 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d1 v)%7)
private def l1 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d1 v)%7)
private def s1 (v : Nat) : Bool := decide (7 ≤ d1 v)
private def f2 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d2 v)%7)
private def l2 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d2 v)%7)
private def s2 (v : Nat) : Bool := decide (7 ≤ d2 v)
private def f3 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d3 v)%7)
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
private def f7 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d7 v)%7)
private def l7 (v : Nat) : Fin 7 := Fin.ofNat 7 ((d7 v)%7)
private def s7 (v : Nat) : Bool := decide (7 ≤ d7 v)

def rename (t : Nat) : Nat :=
  (Transfer.digit 0 .tip (s5 t) (f5 t - f5 t) (l5 t - f5 t))*105413504+((Transfer.digit 1 .tip (s0 t) (f0 t - f5 t) (l0 t - f5 t))*7529536+((Transfer.digit 2 .mark (s3 t) (f3 t - f5 t) (l3 t - f5 t))*537824+((Transfer.digit 3 .mark (s4 t) (f4 t - f5 t) (l4 t - f5 t))*38416+((Transfer.digit 4 .mark (s1 t) (f1 t - f5 t) (l1 t - f5 t))*2744+((Transfer.digit 5 .mark (s2 t) (f2 t - f5 t) (l2 t - f5 t))*196+((Transfer.digit 6 .mark (s6 t) (f6 t - f5 t) (l6 t - f5 t))*14+((Transfer.digit 7 .mark (s7 t) (f7 t - f5 t) (l7 t - f5 t))*1+(0))))))))

private theorem renamed (v : Nat) : rename v = Transfer.reindex [5,0,3,4,1,2,6,7] [.tip,.mark,.mark,.mark,.mark,.mark,.mark,.mark] [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] v := rfl

private theorem sourceKinds : (stencil GateBits.models[1]! 1093).kinds=[.tip,.mark,.mark,.mark,.mark,.mark,.mark,.mark] := by decide +kernel
private theorem targetKinds : (stencil GateBits.models[3]! 2956).kinds=[.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] := by decide +kernel

def image (v : Nat) : Nat := rename v

theorem actual (v : Nat) : image v = transform v := by
  unfold transform
  rw [sourceKinds,targetKinds]
  exact renamed v

end Seven.GateSheet.WideTransfer3x2956
