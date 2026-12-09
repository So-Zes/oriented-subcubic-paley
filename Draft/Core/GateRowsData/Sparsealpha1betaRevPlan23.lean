module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan23

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1098 : Array Nat := (wordBlock 8 60 0x43004300250025a10ba10ba10ba10ba10ba10ba10ba10b000000000000000000000000000000000000000000000000a100a10000000000 ++
      wordBlock 8 4 0x0).toArray
def d1098 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 4) .zero, .directed (.low 1) (.high 1), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 3 60 0x1040c328a28a28a28a000000000000000000208000 ++
      wordBlock 3 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1098_0 : List Nat := wordBlock 22 60 0xb9dbdee8273ba3ddeea8bbbb3f1ee9ae6ba6bcf2b3178b89de70c37bbf0bef270fbcf1fef675f7a49bdefd9f7c1eb233cf88d86e236ebc8dd99238ee48e5d42378a48de2c2b9e40bee2c2440749fa0327fd7ca14cf2868acc174f1fb32c805802033cc9218c2490e892ef224c680a3032310eec81af020ac1082ff3e1041c8463221244493f952527ac94fa92936b0a55b62d3dd3b515eed736bc551bf18a07d58df35a3cc ++
      wordBlock 22 40 0x6c3865b35256dd5d4f45894e75c177a696e93b5ba9856f5dd5b90416f94f5bfb71700f74365832f7164fe2603f92b0ffba43f55710375c413641055fc604791c2c540fa1804a82d22e8f10d905864ff25a0a49691e25be80970c625fed0983ea25d25e9749a36182c998f1ee7323
theorem h1098_0 : d1098.checked b1098_0=true := by decide +kernel

def b1098_1 : List Nat := wordBlock 21 47 0x243ff12a098d2a6c6750e358011ad57916504aa050d52126aec739573dcc66ae6cca0b811ad87106e164378bc239f1b20525afaae5831c6c2b09a046dce76ae892574740a6169370dc6d9d7c6cf38b68541b239eda7706d57136d295d356e886874d2a7a7006d572a2bb84f5e1e0af218db7f7edb7b56e7e9b76a2d
theorem h1098_1 : d1098.checked b1098_1=true := by decide +kernel

def bad1098 : List Nat := (b1098_0 ++ b1098_1)
theorem ok1098 : d1098.checked bad1098=true :=
  (PointBits.Chart.checked_append _ h1098_0 h1098_1)

end Seven.GateBits.Sparsealpha1betaRevPlan23
