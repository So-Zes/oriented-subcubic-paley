module

public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs403FSound
public import Draft.Core.GateRowsData.Hubs435FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2303

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs403F.chart Hubs435F.chart
abbrev Covered := Masks.Cover ⟨98,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xab8e205, 0xd55c403, 0xc6c7806, 0xb8cea3e,
   0xd4a38a9, 0x1820fc7805, 0x18e3495c0e, 0x1752a8d23c,
   0x1589c4d203, 0xd49c605, 0x1aaa80ce03, 0x1a21d47c0d]

def area0 : Nat := 0xf7fe3ffe77ff7fffffefffbdfffffffffffffff0dfffffffffdff14dff7fc7ff7fd7ffe7fffdfffffdffffffffff6fffff2fa2bffe577feffdfff7bfffff7ffdfff6fedf795dedb7fffc537f6fdf7fc7fbafffff5fffffffffffffffff7ffc77ffff2fbaffb5d64be8fdeff7fffefffbfdeee23fdfffffbaeefef7ffcbecfd74be8e43577ffff5751fdfd751fdfd77ffd75fffafeebff0259bfc0ff90d62fa03fe435836cc37c000826fbff

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x18a2b86e05, 0x18d8f03612, 0x18d8e02601, 0x1aa1c4983f,
   0x18e3c0e054, 0x1549f82c06, 0x1a90e04c07, 0x1aa8f02e04,
   0x18e1006a03, 0x18138cea1c, 0x1aab895207, 0x1571c03e02]

def area1 : Nat := 0xb8ef90ff4be802bcfef2fb8eff3fbcbef3bbcff90ffcfe92f0dc398fedfcff3a6bf73d1847bfffdfcfb3c4b7f7fedfcbf3fbfc6b8b08cebbb8eee33b8eee3bf9deebb1ae0e93b8ec4b8f9fdefe04804b8bced9660860338659bffffdfd866b8edffe6199866adfee13a0b6e3db8f6f7df9fde77b8f4771a0bf8661ae3dbfe4becbbaaff92da8f682fe4bca9bfef710decfecbb1fe3ee70480ffbb88c120b88eea30483e67bc8cbf3b88ffff

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x13897c0602, 0x1711e07803, 0x1a932c1205, 0x18e3886e06,
   0x1712507806, 0x171a987c07, 0x1aa9c08e15, 0x1551acca38,
   0x1aa9c40c03, 0x15517c6405, 0x1aa1c0a034, 0x16d8f00a01]

def area2 : Nat := 0x90cc670ca34670082328d19c36ff18e0670dbfc22099ee67bd4ff63ddb7753f492530c988f6fdddfd1044d3777f58e773fc43f08dd37743b4105104d1bf4efd1ef46fd57f57fc23f52fc03767d4925774492539cc0356794f777fdddf5104082367dd4dc670c2175270001104d9df6f7d49e423dddf737d9df777d0746f051656794104090d9ff677d37767dd9f7097d9ff6fd5064000506541908202080000208506400008200005065619

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x19e9d47c07, 0x1aa8f02e0a, 0x1571d43e0f, 0x1571c45e1c,
   0x171adc7c1c, 0x1719d47832, 0x1aa1c40a01, 0x1aab6c0a03,
   0x1aab6c0c03, 0x18e0fc1e03, 0x1549f82e05, 0x1a92a46e05]

def area3 : Nat := 0x12aa21eecf800076b8000769bfbeecf9dae76bbfbefefbb3edeec000e5b797fe5b5f5f7cdff7ffffde57fdfff7ffffffff10204085d6587f10217597d6d7597dedf5b5d65f5b0001c7e12a8408000000012a8000328c4080000cab12a800012a8408842221e842292a00017597dec611fded7595d65f7b8422b3ed424000e53692bf53d7597dee108fdfdf5bfd75f7be5b7f7b184621eedff95f64918561845f35edfc6117ddf94dfd77f7f

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x13893c6e06, 0x1aab802c07, 0x18e1c05807, 0x1aab815407,
   0x18c38cea09, 0x171aa07c13, 0x1aa1c4981e, 0x1702a4b032,
   0x18e2a4e034, 0x1801d47037, 0x1919d47037, 0x18e1a07638]

def area4 : Nat := 0x836b8dae109ce6b39a000610bcfee10bce6f39b842f3fbcfe1005847d865ce733980000001eff9005ce70001619d867ce7067010c0000dae32980000000ca6000000004300000260dae143194e7109dee33984000001ce67109dee77b84001001dee830a0c200024c3020000000036db0000080000161902020c2836a0da61098470000000610a0c26109847610800063698df5c75045800114d80036194117045d114000d86565d000375d

theorem checked4 : Covered area4 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x1a94648c38, 0x1a919cca3c, 0x171aa4e044]

def area5 : Nat := 0x82800008280000000000000020a0828000000020a082820a08280000828000000000a800020a082a000002a20a082820a02218000000000000000a802a000002a08ae00000a800000a802a00000000000000000000000000000000000000000000a82218000000088600000a8000000022b888602a0000000088600000008280000000000000000008280000000000000000000000000828088600000000000000828088600000000000886

theorem checked5 : Covered area5 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs5 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F2303

namespace Seven.GateStar.Bank

theorem r024403435 : AllLabels ⟨0,2,4⟩ ⟨4,0,3⟩ ⟨4,3,5⟩ :=
  Masks.labels Hubs024N.fits Hubs403F.fits Hubs435F.fits Hubs024N.sound Hubs403F.sound Hubs435F.sound Joint.F2303.complete.read

end Seven.GateStar.Bank
