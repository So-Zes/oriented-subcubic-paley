module

public import Draft.Core.GatePackedScalar
public import Draft.Core.GateRowsData.AlphaIrreducible14ModesScalarFields1325

@[expose] public section

/-! # The scalar map on the ordered boundary of the printed graph -/

namespace Seven.GateSheet.ScalarOrbit1x1325

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def d0 (v : Nat) : Nat := v/6588344
private def d1 (v : Nat) : Nat := (v%6588344)/134456
private def d2 (v : Nat) : Nat := ((v%6588344)%134456)/9604
private def d3 (v : Nat) : Nat := (((v%6588344)%134456)%9604)/686
private def d4 (v : Nat) : Nat := ((((v%6588344)%134456)%9604)%686)/14
private def d5 (v : Nat) : Nat := (((((v%6588344)%134456)%9604)%686)%14)/1

def twice (v : Nat) : Nat := (Scalars.doubleDigit .tip true (d0 v))*6588344+((Scalars.doubleDigit .run false (d1 v))*134456+((Scalars.doubleDigit .mark false (d2 v))*9604+((Scalars.doubleDigit .mark false (d3 v))*686+((Scalars.doubleDigit .run false (d4 v))*14+((Scalars.doubleDigit .mark false (d5 v))*1+(0))))))

theorem actual (v : Nat) : twice v = Scalars.doubleCode [.tip,.run,.mark,.mark,.run,.mark] v := rfl

theorem kinds : ((GateBits.models[1]!.layout AlphaIrreducible14Modes.m1325.code).cells.map Cell.kind) = [.tip,.run,.mark,.mark,.run,.mark] := by decide +kernel

def four (w : Nat) : Nat := twice (twice w)

end Seven.GateSheet.ScalarOrbit1x1325
