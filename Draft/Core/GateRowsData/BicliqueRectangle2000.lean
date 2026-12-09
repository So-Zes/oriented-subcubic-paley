module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs305FSound
public import Draft.Core.GateRowsData.Hubs543FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2000

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs305F.chart Hubs543F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcba0ab3, 0xbd0f459, 0xbb12449, 0x1933b06c08,
   0x149124400d, 0x1931949210, 0x17a1e83815, 0x1841dcb20b,
   0x17a9246827, 0x1929e8b20a, 0x1963b0200c, 0x17a2ec2808]

def area0 : Nat := 0xfed236e466407f7c0007f3a16f34ffffeffff18057fe079d2cffffeefffffff7dee8fffffc02e4602f8dfffffffffffffffefbffffffffff7d9f77f3bfffbeffffffffffdf67ddfcefffefb3eefe77fff7ddffffffffbb901fc147ff97fc997128ff0002e805bbc2777203f828ffc000fee5fef3802bdd01b7f84cae7ffb7fbffe573765addfff2b9bb2d6efff95cdd96b77ffcbffffbfffffe5ff665ede7ffbb9fffdfefffdfffbfffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1971e8460e, 0x151a489808, 0x182accb20c, 0x199bd0a81e,
   0x1762482608, 0x19f3d0b20d, 0x162204b010, 0x1929e8400a,
   0x197431760f, 0x14da484010, 0x1781888808, 0xcf9d810]

def area1 : Nat := 0x3b444050100011fe6c000816800dff708803637d7fba440530003bdc22008800000000000007fff70880b603fffb84405b1bebfdd220299da3fee9180448d1ef708c02237fffba4405b23fffdc2302d9df7fee91814c7bb5a314005002f9bac00800feeff8c5fff580beeef0020a0000f6017e301d72fbf7fffe6019540cfb5d67501effafd7bbffffffffffdc03ffbadffbbeea03dfb5fae30000a060000a3fbb7e3147fd63ffffbcbf9a8

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x149164260e, 0x17aa486216, 0x1994558249, 0x1411241608,
   0x16a188b008, 0x192954400b, 0x19aa40b20b, 0x192acc920d,
   0x1973d02c10, 0x1762046a10, 0x1973b0f413, 0x17dbac7e08]

def area2 : Nat := 0xea100116db3fb50b1ab800000005ff7858d00d46c6ee9800068363676c01be000f4e0bdb33a040001b6cfe002c68c000000037fff5e340751b1bbb6d9ffa85ff7dfedff802c68c0364ce8163466db3ff50b1ab80d933600aa02e28f80178b83fd40d4836fc18000c000ef5fbf1a952000119100853150001fd47d483c5e76e037a41a2e3a20129200aa020002090380cedc06700a8000fea06cc1a2e0dc51f120dbf06000309157d39fd69d

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x19f3c82e10, 0x17a24c6e10, 0x1762481e08, 0x17aa986808,
   0x1411ac8808, 0x14c248400c, 0x1931246a10, 0x1971e83c16,
   0x1a13b0921c, 0x1599645807, 0x17e2489207, 0x18724d0008]

def area3 : Nat := 0xfe9d1afc66c06b6e817831e004ef7e759a37e00037b9742ff12d91dcfe168dfde2eedd7f460006f7c8807f2ffbfbbfd7ff97bdfddfebffcb6c800031e03fef57fffbfa37d3373944dbf9699bdffe3ffff6edffff3ffef8d1e02011096ffad000ebc7000000000000750002880c000000000000000000000000000b774680015e391a200000af0e58d1a0000009d4000a2030000000000000005bba34000af1c000000000001fdfafa30fa84

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x181164400c, 0x17a284b20d, 0x19dbd0b20d, 0x182964400f,
   0xaed2408, 0xc949220, 0x194bb01007, 0x1599641e07,
   0x17d9242007, 0x1a54944007, 0x1971e84e07, 0x1a0c156607]

def area4 : Nat := 0xe40398002000004c0c0004a03926f69d5a700000000000000e4039a3470c00000011a38600000000000001c9373468f380e49bda7579c0004c0c0004a00000008d1c300000000000000000000000000724dcc0014a000000000000008d980c68300000004a7560803fc425fef04191b3ff71b80720174bcffebe5420003d000033f6603da7c00108012fd5c30c8f9ffb9dc03900025e74f040215c01eff2f9c000000000000fd9cbfebe180

theorem checked4 : Covered area4 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x1491241608, 0x1411801a08, 0x1411242008, 0x1599e82208,
   0x15da403408, 0x194b707e08, 0x17c3509208, 0x17d124400a,
   0x17a2ecf40b, 0x1761a0200c, 0x1971e83c0e, 0x1761e83e0f]

def area5 : Nat := 0xfe300007e1dfff180003700dd9002a0088dca0000500006c546100007e1dba3001402f1f9fe840198b807ecc21500fc7f7ee10a807e3fbfd080331700fff840a01f8fffd42000000011fe102e67e3ffff18140371bdfddf3a00880400000000000006400a80220100000000000003f890173ad368000000000000180005ceb4c8000000075a643ddf3a008804030000b9d6990fe24000eb4da00000000000000000003ad321eef9d01d69b0

theorem checked5 : Covered area5 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x1973d04410, 0x1761f48e10, 0x1491642a13, 0x14715c9220,
   0x1973acf461]

def area6 : Nat := 0xbf703013e00000000000000027cc0c040227c000002cdd13e2d400167e89f5fb818bbf44fa7cc0c5dba27c000002cdc0002d400003e00016a00001f44f8b500059f800000000000000000000000000000000000001fcfd10000f80013e606020005e00024002089f000000b3701780009000800fe6e080006800000000000002f000120010017800090008000000000000005e2d424003e0004f9818080

theorem checked6 : Covered area6 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs6 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6)))

end Seven.GateStar.Joint.F2000

namespace Seven.GateStar.Bank

theorem r014305543 : AllLabels ⟨0,1,4⟩ ⟨3,0,5⟩ ⟨5,4,3⟩ :=
  Masks.labels Hubs014N.fits Hubs305F.fits Hubs543F.fits Hubs014N.sound Hubs305F.sound Hubs543F.sound Joint.F2000.complete.read

end Seven.GateStar.Bank
