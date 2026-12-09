module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs210FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1058

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs041F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xb90e439, 0xc755672, 0xd5a3a39, 0xb915639,
   0xd58e439, 0xd59c8ab, 0xc75c872, 0x1a34755604,
   0x18e9c86429, 0x1ab3f5902e, 0x1a32acc812, 0x1ab0e46618]

def area0 : Nat := 0xffffffffff7bfffffffffffffffffffffffffffffffffff7fffffffffff7bfffffffffffffffffffffffffffffffffff7f7fffffffff7bffffbfffffffffffffff7ffffffffffbfff7fffffffffff7bfffffffffffffffffffffffffffffffffff7ffffeffbff77befffbfff7ffffffffffffffffffdfffbfff7f7ff6ffbfff7bfffeffffbfffffffffff7ffffffffffffff7f7ff6ffbfff7beffeffff3fffffffffff7ffffffdfffffff7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x18e9c87830, 0xd39c894, 0x1ab4347201, 0xcda2a9b,
   0x1a31a85a01, 0x1559445004, 0xd5a3a9b, 0xd5a2aab,
   0x1ab3500801, 0x1559a80802, 0x1391446002, 0x18eb0ce402]

def area1 : Nat := 0x453228a982efcc6318ecc88238cf3e31fce631aecc0e19509d304db69efc5acfedec23f8af5bf3eb73b7fa8eeabfe9f5a7d3075b1defe5a6f7deada00015f49efb9f7633aa985edf5a100034a1fe7e19ec43629adc3798fbe6b18de02771d7a5f495d3077bbfefe5bcd6f4208dc37dbf3ef31bde02778d7e9f5bdd737ca7da6efceff9eefff08d8c49afffcfbbbeefffedf58fd327eeffe7e5bcffbee6bffbf9cf3ee7bcffbbffaffb9f49f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcda3aab, 0x1558e44001, 0x1518d45001, 0x16a1683002,
   0x1559c48428]

def area2 : Nat := 0xa580845d454014213fd3d9475cd5fd7671820a5115944096021008416514014212905200359d0093421240088410400040a580845f540004213fd7f9455d55fd7671a60ad955944096825c0840c014014212292000358d8adb421800200200020070210084000000042100000000084009342100000000000004824c0000800000000229200000008a48000800200200020030a480005f540000003fd7f9455d55f47651a60ad955944092

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 1372 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1058

namespace Seven.GateStar.Bank

theorem r005041210 : AllLabels ⟨0,0,5⟩ ⟨0,4,1⟩ ⟨2,1,0⟩ :=
  Masks.labels Hubs005N.fits Hubs041F.fits Hubs210F.fits Hubs005N.sound Hubs041F.sound Hubs210F.sound Joint.F1058.complete.read

end Seven.GateStar.Bank
