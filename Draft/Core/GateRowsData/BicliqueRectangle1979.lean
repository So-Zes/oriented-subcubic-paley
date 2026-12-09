module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs012FSound
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs230FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1979

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs230F.chart Hubs012F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1191d1ca3b, 0x11a9d9ca3a, 0x132384ec3b, 0x127555943a,
   0x10f554ec01, 0x105c6dca02, 0x1052b9ca01, 0x11e385503a,
   0x11919a303b, 0x121b15503a, 0x1191da303b, 0x11f8cea074]

def area0 : Nat := 0x1994df8f57fed50b7cf9ebf77a058f3658fce9d0900e0d399e816fdc9e3f00d3a040091a3fffdbbf77affbf7edffffefffee96fdf9ebffffcb7ffef5fffffdbff7dfffffdedf387ffddfbf6ffdf77fffffb7ffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0800010b94000000000000000000000000

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x11a8da3074, 0x119b955076, 0x1271d5943a, 0x150195ca3a,
   0x10497cec01, 0x107d51503d, 0x103aa23c73, 0x136c62a2ac,
   0x1270cea074, 0x1048f9ca01, 0x104864ec01, 0x103b9a3073]

def area1 : Nat := 0x30344893081caa77419b9e6c1034e900800e9216a4c2a50e4c0d3a5021c3a7e1e24d9ce5e5d3fffedcf3fba9ef6c6e51f4e8f3a403933e646140814e1c1d36f968872e9f9fd9367397940d3a5021c3a420048100040042903854a9d200000000000004049c2022a48852070a953a400000000000000000000000014a49e352af482024e101152442903854a9d200000000000004049c2022a48200481000400529278d4abd2

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xb98e63d, 0x1072a1cc3d, 0x10b9cea03d, 0x10e1cea03d,
   0xab4ec01, 0x101396a601, 0x101aa0ec01, 0x10b376a03d,
   0x10ab9a3073, 0x10746aa03d, 0x106855c273, 0x10508ce83d]

def area2 : Nat := 0xca810648b917200c0800810bffbeffdefff7c197224c2950f7ffdfb73efdbdb3f5e8d73b4000000000001ffffbfef7ffbffefbf77bffdf200c0800810bffbfeddeffffd95322c93762e4cb912614a97675c8b34fdc9c7cf8e0418d928540c401548ff6feff1aaf6bc78f1a0400b14d9e2e44a1d36edd1f625de913060a112874a9fb65c8943a7ffffbfc6a3daa6cf172250e9b76e8fb12ef4fbff67d8977a7ffffbfc6a3dbffffdfe35ded

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x10faa0ec01, 0x1052b0ec01, 0x1098a9cc3a, 0x116175cca8,
   0x109c7aa03a, 0x1169715076, 0x10d376303b, 0xd4634ac,
   0x1170bdcca8, 0xb99503a, 0xc61c273, 0x11f1715076]

def area3 : Nat := 0x7260c08102003ffdebebffbd2c58302000800fffbddeed4fdfeda9367d538c000000000001fbffefdf7dfbffe38deed4f5f265c8930a4cbffdebebffbd3c98302040800e6c1810204007ffef6edfb7fce873b16393bfffdf5bf9e9fff7e38da854f4ffded76ff77ddff47152250d5fb6acd9f54eb220ca850e4cbfffff6fc7a7fffff7bf7ffbffff3bdcb9d9ff7fdded5cf4ffffffd7fe7e7fffdffb7e3d3fed41958a9c9f7

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xd42343b, 0x127b76303b, 0x109839cc3a, 0x10681dc273,
   0x112054e83b, 0x1010ee3c01, 0x1053ca3c3b, 0x10536a3c3b,
   0x1073963c01, 0x11945aa074, 0x103ab0ec01, 0x11e4e9503a]

def area4 : Nat := 0x2250e913060a3d6e76bbdbcdff5cedbaf5e09f8d4fbed293e71e84dbf5e9d7529f7e9cb850000000000000f1b9dbed6f3fbd72fdfbd78e7c6c52f34fcdbfbdffdce9c6a44a1d2260c140000000000007f7f7efbdbcffeb43a47e38f80240095281002250edd3170a6401930040002200093004c0974a1dbb72e5c880024c013025db876fdebd73a94fbf4e5c2954a1dba62e14fad0eddf9f3e004a100010097eb43b77e7cf8000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x107c79c2a8, 0x10a9baa074, 0x1193eaa074, 0x10a3f9cca8,
   0x10aab23073, 0x106a85ca02, 0x1054615a76, 0x119b95503a,
   0x10a4e9503a, 0x10f2b1cc3a, 0x1072a1cc3b, 0x1010f15a01]

def area5 : Nat := 0x89952004a93234481103000d3b67cddbbf6e939f1ba87ee3e95ead92b76bd74cf9bb77edd0000000000001fbfff65fff7eddebff6ff7bf0000000000003a67cddbbf6e9132a400952648d9f316cfdba4efefea3ff9f853ab44885a750a344ac1ab16cd1b376cd5bb2440000244082042844a152a19b346ad9b972488000048810428d1ab46ad5b366cddb372e4910000091020850a112854a876cd13b36ecdb77efddbb5efc081402402910

theorem checked5 : Covered area5 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x103aa1cc3b, 0x107b95503a, 0x135d4234ac, 0x105b863076,
   0xd4dca02, 0x110ab1cc3a, 0x1020e95a01, 0x10bab2343b,
   0x1052b5cc3a, 0x105479c273, 0x103d3d5a01, 0x1061d15a01]

def area6 : Nat := 0xecbb76e6dbbb000444bd7204ff7eddbb76eed83d7af54981afdfbd7efdfbd66ddab7665d88000000000001dbf7efddbf76fdfbd7efdfb9009028542002bf6ed5bbf6ef51952edc9b766e93376aa512f76fdfbf76fdf80002052a00200240a150800a952204a912006445d79d7e95d2040111200c193375efdd853ddb3a7ef9a286e996af7e91eb266ebdfbf4af93375efdd8730000814a80086445d79d7e95e548b57af4834000000000000

theorem checked6 : Covered area6 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x10236a3c02, 0x101226a601, 0x106ab0ec01, 0x110a7ea274,
   0x10a09ea63a]

def area7 : Nat := 0x50e81004001136d5fbf342cb0000000000000c99722441900648b912204802410b10340080000000000000db57efcd0b2c004990000c003245c8910240163a5c81a00449042c40d00200000000000003245c8910240000000000000000000000000000000000000000000000000000000000000000000000000004869f2068c1000000000000000000000000000093200018000000000000000000000000000000000000000000000000000

theorem checked7 : Covered area7 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs7 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7))) = mask 1372 := by decide +kernel
  exact covers ▸ (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7)))

end Seven.GateStar.Joint.F1979

namespace Seven.GateStar.Bank

theorem r014230012 : AllLabels ⟨0,1,4⟩ ⟨2,3,0⟩ ⟨0,1,2⟩ :=
  Masks.labels Hubs014N.fits Hubs230F.fits Hubs012F.fits Hubs014N.sound Hubs230F.sound Hubs012F.sound Joint.F1979.complete.read

end Seven.GateStar.Bank
