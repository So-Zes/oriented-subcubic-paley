import Draft.Core.ThroughMask0
import Draft.Core.ThroughMask1
import Draft.Core.ThroughMask2
import Draft.Core.ThroughMask3
import Draft.Core.ThroughMask4
import Draft.Core.ThroughMask5
import Draft.Core.ThroughMask6
import Draft.Core.ThroughMask7
import Draft.Core.ThroughMask8


namespace Seven.Through.Frame

def keys (i : Nat) : Nat :=
  match i / 140 with
  | 0 => keys0[i % 140]?.getD 0
  | 1 => keys1[i % 140]?.getD 0
  | 2 => keys2[i % 140]?.getD 0
  | 3 => keys3[i % 140]?.getD 0
  | 4 => keys4[i % 140]?.getD 0
  | 5 => keys5[i % 140]?.getD 0
  | 6 => keys6[i % 140]?.getD 0
  | 7 => keys7[i % 140]?.getD 0
  | 8 => keys8[i % 140]?.getD 0
  | _ => 0

end Seven.Through.Frame
