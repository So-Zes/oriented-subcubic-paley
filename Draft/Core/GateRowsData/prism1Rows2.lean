module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix0222
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.prism1Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism1 elementary gate -/

namespace Seven.GateBits.prism1Rows2

def input0 : Chunk := ⟨0,
      wordBlock 18 37 0x587319474684b5a475911d949ce644d9a92a9096b02bb2073d01ccaab32ab70b4e52d5a1472e51ec568d85a62dc10d705ba1c5d875aa535694ec2a0a6c414c189308c98444d35a593d2562c866a4ba3253064a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism1Modes.m3246.check models[5]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 18 24 0x9a92e8c94c1928aadd2ab94b56a35acd3d2e51e2d8b0d705a21d56875ba53b19a9768ca6a86c30653c4360189408c84444a35a4d3d26⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism1Modes.m1788.check models[5]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 22 0x35a593d259a92e8c94c1928aadd2ab94b56a4f4b9478b51ecd68dc62c35c1688755a1d6e94ec66a5da86c0189408c84444a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism1Modes.m1626.check models[5]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 40 0xc1d9b32c4cccbb336e62a51d87394a5a8c4db9136e51dc292f32aeccc98aab32d394b56835d593ce551cb947b15a361698b70435c12e871761d6a94d5a53b09ae2ea0a6a82cf1053c4174189308c98444d35a598b21a3253064a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism1Modes.m9024.check models[5]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 18 42 0x63495d893991368696a849ae44db94770a4bc424f33260614c22a611434aab32ab70b4e52d5a13ce551cb947b15a361698b70435c16e871761d6a94d5a53b09ae2ea0a6a82cf1053c4374189308c98444d35a593d2562c866a4ba3253064a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism1Modes.m7566.check models[5]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 36 0x8ab8451d35a513d2162c9a5273991366a4aa324ea0aec193710732aaccaadc2d394b56851cb947b15a361698b704361c5d875aa535694ec2a0a6c414c189308c98444d35a593d2562c866a4ba3253064a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism1Modes.m3192.check models[5]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 18 22 0x61d59c76e75c05d756865aa59939a10a8b8bbaa12eb8bc33973c42081cc404d101ccb2ae34a5935255947587269a12f0c4d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism1Modes.m2706.check models[5]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 18 41 0x20c4aa324ea126b91370726c42bb32aed1928185308a98450d2aaccaadc2d394b56835d593ce551cb947b15a361c10d704b9c16e871761d6a94d5a53b09ae2ea0a6a82cea1b3c414f105dc4374189308c98444d35a593d2562c87064a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism1Modes.m7404.check models[5]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 18 25 0x253b0a829b10532ab74aae52d5a8d6b34f4b9478b51ecd68dc705a21d56875ba53b19a97710d8062502321111293d2662c966a4da325b064b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism1Modes.m1572.check models[5]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 18 43 0x44ae14a58684b2d2b8c6ae4cc998b2663495ab218292e0c4d949ce644da1a5a8c93a7253064dd01cf464a2ab70b4e52d5a147b15a361698b70435c16e87176535694ec2a0a6a86cf1053c4374189308c98444d35a593d2562c866a4ba3253064a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism1Modes.m1086.check models[5]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 18 23 0x16cdc5b376136884dba5b9396ec6a5b1bb21312dccd908129609494484a1212cb6ae36a4cda944dc856d1d6049a6c4aa024f004d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism1Modes.m7350.check models[5]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 18 21 0xa4e55262d6cdd76c06135684dba5b93a96c6ec84c4b73364204ab8251d121ccb6ae36a516d1d6049a6c4da025b004d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism1Modes.m6864.check models[5]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 41 0x1d902b92073244062a02318111c046ae3624d332699134185308a98450d2aaccaadc2d394b56851cb947b15a361698b70435c16e871761d6a94d5a53b09ae2ea0b3a86cf1053c4374189308c98444d35a593d2562c866a4ba3253064a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism1Modes.m2472.check models[5]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 18 39 0x33242ccb102318112a044ae5a4618b26949c28c93c1934185308a98450d2aaccaadc2d394b56835d593ce551cb947b15a62dc10d871761d6a94d5a6b8ba829aa0b3c414f105d0624c232635a593d2562c866a4ba3253064a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism1Modes.m1014.check models[5]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 26 0x71db9d7569664e698ba2e4eabb3bae2f1cddcf3941093081cc212510134b2ae34a50d2964d485651d61c858726961ce684aa2a4e8a94c312b0c4d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism1Modes.m528.check models[5]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 18 41 0xc6ae474758b266ac860c4a8a9ce9c94d1928185308a98450d2aaccaadc2d394b56835d593ce551cb947b15a361698b70435c12e871761d6a94d5a53b09ae2ea0a6a82cf1053c4174189308c98444d35a593d2562c866a4ba3253064a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism1Modes.m852.check models[5]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 18 41 0x10d256ac860c4da1a5a90aea72534073d1928185308a98450d2aaccaadc2d394b56835d593ce551cb947b15a361698b70435c12e705ba1c5d875aa535694ec26b8ba829aa1b3c414f10dd0624c2326111353d2562c866a4ba3253064a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism1Modes.m366.check models[5]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 18 24 0x96e4e6c5da062ea5b1bb21300cdc4b6312dccd908129404ab8252109494484a121ccb6ae36a5137214dc996d1d6049a5a739b12b004d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism1Modes.m798.check models[5]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 18 25 0x2136884dba5a5396e4e5bb3a064ea5b0a96c6ec84c039712d8c4b73364204a50251d09484484a121ccb6ae36a4d37215b47581259b12a8093⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism1Modes.m312.check models[5]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 18 25 0x2136884dba5a5396e4e5bb3a064ea5b0a96c6ec84c039712d8c4b73364204a50251d09484484a121ccb6ae36a4d37215b47581259b12a8093⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism1Modes.m150.check models[5]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 41 0x144cd513d564c88664e5872966426842baa333c2ccf189443161d8587a1aa9cf0ccac352b1d1d11abb182a044742073101cc40ae2cab8d2d44d685651d61d29c62a71d29d631961ce694aa2e86aa1caa8c6aba1c70731c2ac73533c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism1Modes.m9244.check models[5]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 18 19 0x1874a71d2a58739a52a8ba1aa872e431ba8730cd4c70ab321c28b50d2ae4d47545a1758aa194a9a1ceea31⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism1Modes.m4870.check models[5]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 40 0x2abc4ab5c4f6a946ca51bc547aa63529a11d6a871c02e710c5d94a7a529ea1c82e860d4a875721daa8a9ce53949ad726ba1a365290aea7072a01da80ceb5a1af0aac0aeb9687062ac18c7101dc81cf322eccb534073d4b535631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism1Modes.m2521.check models[5]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 18 60 0x876521daa876b2235e8f196539494e8256729aa2e6b4b9ad666b5ca30aa8cd4a3696a033a8196a0f5a847aa1a5a86aea3a0af0aac08bb02bac431b9642e5a8c18ab06cac1c5b074ac4077102ec419710d6c63432065cc8bb3260ccb2332f0d01cf40f5d18ab4632d19cb52d0d4b5352f0d58c418ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 11 0x1c1ab71521d95876581d9907a529e9587a871eb19871d61cd4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism1Modes.m9082.check models[5]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨1,
      wordBlock 18 60 0x76529d95a76589d9937a529ea1c876aa23668f58a527494a1a52f494e5264459a9126ba1a1e868da2a464e9c2aa8076a033a81cea0aea88d2b429af0aabc84b10c6c5a9b90a6e445b9236e81aba20f0666c1b470ad4c4077102ec4477182accb5332f4ccc1b3429d01cf40cdd18c75234d4b50aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 6 0x68599c0ae70419c11d748d1d913⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism1Modes.m9082.check models[5]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 18 49 0x253949ad729c2aad686bc2ab90770ad4c60ab322ed4b53563108c5844652d56168f062c05c16694ea28c84a864f06420d474687366528187311474d74a4f3518a1c628c5c11d7652a6ba1a30728c2aa82bae5a1c18c71073ccb50aad435ab93d1d51e85d82a8752a6a73b90c7321c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism1Modes.m4708.check models[5]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 60 0x7052dc1ab760cdd87376441d9907a529ea1c7ac661d5c876ae1dac88d7a2ba18f19652d4959ca6a8b9ad626b59a1e868c65a33528da1a3696a031a80cea073a81d6a0f5a847abc2ab02bae41cb947706cac1c5b0ad4c407710abc4477111ec457b2075cc98332aed18c74672d4b5352f0d58c418ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 2 0x5a529c0ae⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism1Modes.m7624.check models[5]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 18 60 0x7a8721d5c8764e1d948ae86336694916528694bd253949590a6a449ad6a8c62a33369193a70aaa031a80cea11da8686a234af0aac5a9b9116e4cdb9406e51dba20f0666c1b3706d1c1d9b10d4c4477182ac88d322f4cc90f3245cc98b32aeccc1b3366cd0a74073d0337462ad48d352f4d58c4aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 10 0x5a569c031700d1c0ae710c5d90676445d9137664de95a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism1Modes.m7624.check models[5]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 18 60 0x8cea23c65949ce5394959ca6b4a9ad726b5e9aeae87a1a322e8da1a36969c1ca807aa035a8696a21cad686b5a8af0aabcacb022ec5a8b96a2e88bc186706c8c1b2b06d4c1b5b101cc4077101ec419710d6c43d7182ac63432065c81cf322acc98332f0cd197462ad18c74672d4b5352f0d58c418ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 11 0x651d7052dc15e710c5d94a7a529e9587ac660d4a876ae1dac⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism1Modes.m3250.check models[5]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 18 60 0x949d2539495e466b5a9ae466ba9a32368d93a368a90aea464e9c1ca8076a033a8686b5a1af0aac0aeb10c6c5a9b9076e429b9232e48db9686e81aba20f061ac18a70666c1b370accc40ab102ec41cf181ac88732234cc8bb3262cc99b32ccccb533429cd11740cdd18ab4631d48d352d4d58c4aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 10 0x7644dd95a82e4e1d5c8758a33668f10a3c459490a5273⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism1Modes.m3250.check models[5]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism1Modes.m3246,[input0]⟩,⟨prism1Modes.m1788,[input1]⟩,⟨prism1Modes.m1626,[input2]⟩,⟨prism1Modes.m9024,[input3]⟩,⟨prism1Modes.m7566,[input4]⟩,⟨prism1Modes.m3192,[input5]⟩,⟨prism1Modes.m2706,[input6]⟩,⟨prism1Modes.m7404,[input7]⟩,⟨prism1Modes.m1572,[input8]⟩,⟨prism1Modes.m1086,[input9]⟩,⟨prism1Modes.m7350,[input10]⟩,⟨prism1Modes.m6864,[input11]⟩,⟨prism1Modes.m2472,[input12]⟩,⟨prism1Modes.m1014,[input13]⟩,⟨prism1Modes.m528,[input14]⟩,⟨prism1Modes.m852,[input15]⟩,⟨prism1Modes.m366,[input16]⟩,⟨prism1Modes.m798,[input17]⟩,⟨prism1Modes.m312,[input18]⟩,⟨prism1Modes.m150,[input19]⟩,⟨prism1Modes.m9244,[input20]⟩,⟨prism1Modes.m4870,[input21]⟩,⟨prism1Modes.m2521,[input22]⟩,⟨prism1Modes.m9082,[input23]⟩,⟨prism1Modes.m9082,[input24]⟩,⟨prism1Modes.m4708,[input25]⟩,⟨prism1Modes.m7624,[input26]⟩,⟨prism1Modes.m7624,[input27]⟩,⟨prism1Modes.m3250,[input28]⟩,⟨prism1Modes.m3250,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[5]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span3246 : prism1Modes.m3246.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span1788 : prism1Modes.m1788.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span1626 : prism1Modes.m1626.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span9024 : prism1Modes.m9024.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span7566 : prism1Modes.m7566.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span3192 : prism1Modes.m3192.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span2706 : prism1Modes.m2706.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span7404 : prism1Modes.m7404.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span1572 : prism1Modes.m1572.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span1086 : prism1Modes.m1086.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span7350 : prism1Modes.m7350.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span6864 : prism1Modes.m6864.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span2472 : prism1Modes.m2472.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span1014 : prism1Modes.m1014.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span528 : prism1Modes.m528.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span852 : prism1Modes.m852.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span366 : prism1Modes.m366.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span798 : prism1Modes.m798.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span312 : prism1Modes.m312.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span150 : prism1Modes.m150.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span9244 : prism1Modes.m9244.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span4870 : prism1Modes.m4870.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span2521 : prism1Modes.m2521.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span9082 : prism1Modes.m9082.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input23 verified23).append (ModeRow.Span.leaf input24 verified24))

theorem span4708 : prism1Modes.m4708.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span7624 : prism1Modes.m7624.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span3250 : prism1Modes.m3250.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.prism1Rows2
