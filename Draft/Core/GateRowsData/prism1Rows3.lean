module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.prism1Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism1 elementary gate -/

namespace Seven.GateBits.prism1Rows3

def input0 : Chunk := ⟨0,
      wordBlock 18 40 0x9610a5990cf0b33c622cb5165a1965281d1d0a9cc46ae710c6a21cc60a810ae044742073084744073102b8b2ae34b5135a159475874a718a9c63171d29d631961ce694aa2e86aa1caa8c6aba1ba8730cd4c70731c2ac73533c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism1Modes.m2764.check models[5]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 18 47 0xb56135bc53daa51b2968ca62d85c0ae875721d9494e526b5ca3652e5a1c1b2832ae161cc651d21d288ad431ab8c74a433511cd447475911d660a9a11d6a871aa317a529ea1c82e862a738ae869c1ca70aab5a1af0aac0aeb10c72073c88734073d18ab4631d4b535631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism1Modes.m8920.check models[5]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 47 0x232ae2ad8546ca62d85c14a870aa1d5c876521daa94b525394a8686e51dc1d2b322accab832ae161cc651d21d28c6ae31d290cd4473511d1d64475982a68475aa1c7a529ea1c82e862a738ae8690aea70aab5a1af0aac0aeb10c72073c88734073d18ab4631d4b535631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism1Modes.m7462.check models[5]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 44 0x700b9d94a875721daa949ce6b5ca80cee5a1c1b2b101dcc8bb32d40cab8587319474874a31ab8c74a433511cd447475911d660a9a11d6a871aa317a529ea1c82e862a738ae8690aea70729c2aad686bc2ab02bac431c81cf221cd01cf4631d4b535631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism1Modes.m3088.check models[5]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 18 48 0x2ad84d6f14f6a946ca51ea968ca875721d9494e526b5ca3652e5a1cc8bb32d4242b9bc2a901ce474a0cab8587319474874a31d2907a1433511cd447475911d660a9a11d6a871aa317a529ea1c82e860d4a8ae869c1ca70aab5a1af0aac0aec81cf221cd18ab4631d4b535631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism1Modes.m2602.check models[5]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 44 0xca9ccaaf12d2b947aa5a4761d5c876aa5273a80cee41dc407432ae161cc651d21d28c6ae31d290cd4473511d1d64475982a68475aa1c6a8c5e94a7a8720ba18352a2a738ae8690aea70729c2aad686bc2ab02bac431c88734073d18ab4631d4b535631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism1Modes.m1144.check models[5]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 18 49 0xb4454f211688370335c0f5763c253069ac066b19a857aa166b95631193c46af33a8070702a31118a8a073502b98cd474b52111da1d2ae94ac2e8735a12a870aba1358c53c2a518c5474a5a529c0ae761ce1cd49a872a11dccab8182a0887044312a9cd46ae62b521d1da352b07a1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism1Modes.m13402.check models[5]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 18 60 0x728b1d91076521d9588457a1bab871d61cd4876521daa876b2535e94d82539494e825672971d66a1c9ad666baba16428c65a32b28cd4a36528da5a80cea065a822ea0f5a8476a1aba8872a3a0ab0cae4c8b96a302c8c18c706d6c1c5b074ac40771065c435b1116c4477115ec6343322ecc98018ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 12 0x4cea146f259c6568ca5a64169ab62d85c0ab70459c11e706adc548⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism1Modes.m9028.check models[5]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 18 60 0x700b9c07370415c11d710a5d105748d1d91376529d95a8464e1c6287652527494a1a52d494d9a5394991166a1c9ab326ba19aea68791a1e868c1ca30aa8c62a3236a01da80cea073a820ea234b821ae48db9686e5a9c18c70666c1b2b101dc40bb1073c4477181ac60ab3286ccbd33366cd0a4aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 12 0x2ad70b4a92d404d74a4f1894791533d168425a329691a5a5696acc⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism1Modes.m9028.check models[5]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 18 50 0xa1cc42ae2ad70ab6151bc547aa625298d4a700b9c033760ce1daa94e526b5ca168687a1a8076a033b907702d4c40b8188b08c5844652d56168f062c05c16694ea2a193c4334187308ab8451d628718a31a3072a0aeb9687062ac41ccaad435ab93d1d51e85d82a8752a6a73b90c7321c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism1Modes.m4654.check models[5]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 18 36 0x62529aa31700b9c0ae7a52a0ba18352a1cd4876521daa8a9ce2ba194b5253949a8726b5ca16868cd4a36529c1ca80ceb5a1af0aac0aeb10c6e51dc0b5306cac4477162ac81cf221ccc8bb4073d18ab52d4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism1Modes.m6679.check models[5]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 18 44 0x2d114d642359c93c844f2b168835a22dc0cd703d6530694c5a6b019ac66a15ea859ae558c464f11ab2a870aba14f0a9463151d29694a62e85c073702b9d8738735252d49a8728cd4b9477074accab8182a0887044312a9cd46ae62b521d1da352b07a1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism1Modes.m13240.check models[5]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 60 0x8f1965394971ca635e9ad2e6b5c9ae866baba30aa8c65a369691aba72b2a0f5a847aa1a5a86aeac32af0aabc2cb022ec0aeb06aec5a8b922302c8c0b430619c18ab06d6c1d2b101dc40af1065c435b111ec457b2065c887322f0cc1973260ccbc34075d03d74631d19cb52d0d4bc35631d59c818ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 10 0x7052dca3176581d9907a871eb19875721d948ae8633a0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism1Modes.m8866.check models[5]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 18 60 0x702b9c10676569d9627664de95a8358a1ba98ae8633668f1163c62949d252d494e526acc9ae4685a1a32368d94a464e9c2aa8476ac1aad0a6c431b821ae41db9216e48db9336e5a9c0b33061ac199b10aec44771629c88d33043cc1173266ccb5332f4ccc1b3366d01cf40cdd18ab52f4d5908aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 2 0x68475a166⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism1Modes.m8866.check models[5]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 60 0x7ac660ba18352a1da88a9ce2ba18cea23c6594e525c729a8726b4a9ad626b5ca16868cd4a36868da5a72b2a0f5a847aa1a5ab0cab5a8af2b2c0aeb06aec431b9072e51dc0b430665c1b2b06d6c42af10d6c4477111ec457b20f5cc1973260ccabb4073d03d74632d19cb52d4d58c75632d59c818ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 4 0x702b9d833761cdd990⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism1Modes.m7408.check models[5]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 18 60 0x7a871eb0182e4e1ba98765223668a9ce33668f18a3d629490a524594bd253949710a6a8ca33368d94a42ba9193a7072a01aad0a6bc2ab02bac431b16a6e083b9116e483b9232e501b94770666c1b3706d1c1c470766c40a710d4c44772073c88d33245cc98b3306ccd9b4073d0337462ad5908aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 5 0x1c0ae74419d9067664de81a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism1Modes.m7408.check models[5]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 18 60 0x9ad2a6b599ad726baba168285a1a30ca8d94a36868da5a70729caca8072a1a1ad686bc2aaf2b2c08bb02bac5a8b822ee41db9222e590b96a302d0c0b530619c199706c8c1b2b06d6c407b1065c435310d6c43d71619c81cf20f5c88733260ccb2340f5d18ab4631d4b4352d4d4bc35631d59c818ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 14 0x59c65c14b76521d94a7ac660ba18352a2a738ae8633608cea25394971ca5c75⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism1Modes.m3034.check models[5]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 18 60 0x949ce527494e4e6b5c9ae866ba9a32368d93a42ba9193a7072a01da80ceac1aad0a6bc2ab02bac431b16a6e083b90a6e484b9236e5a1c186b0629c199b06cac1b3706d1c40a7102ec411710d4c58ab221ccc10f3045cc8d33262cc99b32ccccb5332f4d01cf40cdd18ab4631d48d352d4d58c4aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 12 0x7644dd95a7a069e95a82e4e0ba186e4e1c6288d9a33668f10a3d62⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism1Modes.m3034.check models[5]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 18 60 0x706add87376441d9907a529eb1982e860c658352a1d5c88d7a2a738ae8633a88f196567298d7a6b4b9ad666b5ca16828c65a33528da5a72b2a01ea81cea0f5a847aa3a0ab0cac0abb02bac1abb947706cac1d2b10d6c447b115ec60ab18d0c81cf2075c8bc332aed01cf40f5d19cb52d4d59c818ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 3 0x13dac6ac65c0ae⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism1Modes.m6922.check models[5]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 18 60 0x68599c02e702b9c431748d1d8837664de95a7a8720b9382e861daa8cd9a3c628f58a528694bd2539495e466acca1e868da2a42ba9193a70aaa033a81cea234af0aac0aeb10c6e445b9406e81ac1b470766c2b53111dc60ab2073c88d322f4cc9133284ccc1b3429d01cf40cdd18ab5631d5908aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 5 0xab5c2ad8546f15664da11d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism1Modes.m6922.check models[5]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 60 0x82e860c6586eae23608ae863c6594e5253a0959ca6548995626b4b9ad6685a1a30ca8caca42ba9c1ca72b2a033a8696a3a0ab072ac32ad6a2bc2ab022ec1abb10c6c5a8b9642e5a8ba22f02d0c19cb06cac407b10d6c586718d0c8197221cc8bc33065cc98332f0d03d7462ad19cb5631d59c818ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 9 0x1a11d68579ab1970579ca2c76561d9607a561eb19⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism1Modes.m2548.check models[5]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 18 60 0x68599aa1c760cdd94a76569e95a7a871eb0186ea61c6288d9a33668f10a3c629491a527494e5264459ad726ba1a32368da2a464e9c1ca8076a083a82babc2ab02bac429b10c6e5a1ba06ae883c18c706d1c2b53102ec41171073c58a72234cc10f32ccccb533429d0337462ad18c752d4d58c4aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 4 0x55e45691a5a64da11d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism1Modes.m2548.check models[5]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 43 0xb56151b2968ca876525394b907702d4cc8bb32ae25ab92d1d929ced431d887032ae161cc651d21d28c6ae31d290cd447351911d660a9a11d6a8c5e94a7a8720ba18352a2a738ae8690aea70aab5a1af0aac0aeb10c72073c88734073d18c75631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism1Modes.m6760.check models[5]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 18 45 0x1902ab00c720332abc547aa875728d94c1b2b102e25ab92d1d6e0aa4a73b50c7621c0cab8587319474874a31ab8c74a433511cd447475911d660a9a11d6a871aa317a529ea1c8a9ce2ba1a42ba9c2aad686bc2ab02bac431c81cf221cd01cf4631d4b535631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism1Modes.m928.check models[5]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 18 43 0x147aa8757253949ad7287a1c0b509ad44847527a1901ce4a739352b621c0cab8587319474874a22b50c6ae31d2907a1433511cd447475911d660a9aa1c7a529ea1c8352a2a738ae869c2aad686bc2ab02bac431c81cf221cd01cf462ad4b535631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism1Modes.m442.check models[5]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 18 22 0x4ab8251d121ccaa7336b5137a151ab98ad47252a1d1d9b52aa431a9687121cc4b50121c120a8da7376b526d1dbb52b37a1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism1Modes.m13186.check models[5]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 39 0xa56129684b74a2dd8548ca525296cca5b351811d7687212d484e525b9496e8680aebb0ab0073cd8c5894a728c685a1ab07302d4c58a812ae0947448732dab8dad45b475c82a72529da31969cea431a9686ec1cc4873362a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism1Modes.m8812.check models[5]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 18 39 0xa43129584b7612de8537aa520a948ca5b32a121c84b52139496b525b949b572a41dc48b8151d0a1cd894a728c685a1c0b5012ae0947448732dab8dad45b475c82a72529da31969ce6d4aa90c6a5a1bb073121cc4b53362a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism1Modes.m6706.check models[5]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 18 41 0x158f35ac71915d74c51eb1c8ceba5671995766a61a1a2a9caaaf2aac1aeba22b20f3cd18740f3d59c4ab5c2ad84b56135bc53daa51b2946f15a3298b61700ce1d949ad728d94a80cee41dcc8b818aa08c7044712abcd47ae62c530661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism1Modes.m2530.check models[5]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 18 30 0xb90772073cc8bb4631d4b50688a21a28c68a395751d14563cd915d68575ab1c7ac720a618a98633aea46babcaab06bb20f3d59c418aa2abcd47ae62c521d5da322b0661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism1Modes.m2368.check models[5]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism1Modes.m2764,[input0]⟩,⟨prism1Modes.m8920,[input1]⟩,⟨prism1Modes.m7462,[input2]⟩,⟨prism1Modes.m3088,[input3]⟩,⟨prism1Modes.m2602,[input4]⟩,⟨prism1Modes.m1144,[input5]⟩,⟨prism1Modes.m13402,[input6]⟩,⟨prism1Modes.m9028,[input7]⟩,⟨prism1Modes.m9028,[input8]⟩,⟨prism1Modes.m4654,[input9]⟩,⟨prism1Modes.m6679,[input10]⟩,⟨prism1Modes.m13240,[input11]⟩,⟨prism1Modes.m8866,[input12]⟩,⟨prism1Modes.m8866,[input13]⟩,⟨prism1Modes.m7408,[input14]⟩,⟨prism1Modes.m7408,[input15]⟩,⟨prism1Modes.m3034,[input16]⟩,⟨prism1Modes.m3034,[input17]⟩,⟨prism1Modes.m6922,[input18]⟩,⟨prism1Modes.m6922,[input19]⟩,⟨prism1Modes.m2548,[input20]⟩,⟨prism1Modes.m2548,[input21]⟩,⟨prism1Modes.m6760,[input22]⟩,⟨prism1Modes.m928,[input23]⟩,⟨prism1Modes.m442,[input24]⟩,⟨prism1Modes.m13186,[input25]⟩,⟨prism1Modes.m8812,[input26]⟩,⟨prism1Modes.m6706,[input27]⟩,⟨prism1Modes.m2530,[input28]⟩,⟨prism1Modes.m2368,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[5]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span2764 : prism1Modes.m2764.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span8920 : prism1Modes.m8920.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span7462 : prism1Modes.m7462.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span3088 : prism1Modes.m3088.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span2602 : prism1Modes.m2602.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span1144 : prism1Modes.m1144.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span13402 : prism1Modes.m13402.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span9028 : prism1Modes.m9028.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span4654 : prism1Modes.m4654.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span6679 : prism1Modes.m6679.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span13240 : prism1Modes.m13240.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span8866 : prism1Modes.m8866.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span7408 : prism1Modes.m7408.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span3034 : prism1Modes.m3034.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span6922 : prism1Modes.m6922.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span2548 : prism1Modes.m2548.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span6760 : prism1Modes.m6760.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span928 : prism1Modes.m928.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span442 : prism1Modes.m442.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span13186 : prism1Modes.m13186.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span8812 : prism1Modes.m8812.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span6706 : prism1Modes.m6706.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span2530 : prism1Modes.m2530.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span2368 : prism1Modes.m2368.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.prism1Rows3
