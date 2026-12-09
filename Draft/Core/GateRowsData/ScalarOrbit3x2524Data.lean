module

public import Draft.Core.GatePackedScalar
public import Draft.Core.GateRowsData.BetaIrreducible27ModesScalarFields2524

@[expose] public section

/-! # The scalar map on the ordered boundary of the printed graph -/

namespace Seven.GateSheet.ScalarOrbit3x2524

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def d0 (v : Nat) : Nat := v/105413504
private def d1 (v : Nat) : Nat := (v%105413504)/7529536
private def d2 (v : Nat) : Nat := ((v%105413504)%7529536)/537824
private def d3 (v : Nat) : Nat := (((v%105413504)%7529536)%537824)/38416
private def d4 (v : Nat) : Nat := ((((v%105413504)%7529536)%537824)%38416)/2744
private def d5 (v : Nat) : Nat := (((((v%105413504)%7529536)%537824)%38416)%2744)/196
private def d6 (v : Nat) : Nat := ((((((v%105413504)%7529536)%537824)%38416)%2744)%196)/14
private def d7 (v : Nat) : Nat := (((((((v%105413504)%7529536)%537824)%38416)%2744)%196)%14)/1

def twice (v : Nat) : Nat := (Scalars.doubleDigit .tip true (d0 v))*105413504+((Scalars.doubleDigit .tip false (d1 v))*7529536+((Scalars.doubleDigit .mark false (d2 v))*537824+((Scalars.doubleDigit .mark false (d3 v))*38416+((Scalars.doubleDigit .mark false (d4 v))*2744+((Scalars.doubleDigit .mark false (d5 v))*196+((Scalars.doubleDigit .mark false (d6 v))*14+((Scalars.doubleDigit .mark false (d7 v))*1+(0))))))))

theorem actual (v : Nat) : twice v = Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] v := rfl

theorem kinds : ((GateBits.models[3]!.layout BetaIrreducible27Modes.m2524.code).cells.map Cell.kind) = [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] := by decide +kernel

def four (w : Nat) : Nat := twice (twice w)

end Seven.GateSheet.ScalarOrbit3x2524
