module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.prism1Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism1 elementary gate -/

namespace Seven.GateBits.prism1Rows5

def input0 : Chunk := ⟨0,
      wordBlock 18 36 0x516a145a99664268439a562695a28a71453171cb9d731861aaaab3c7475c431a8873182a042b8111d081cc40ae2cab8d2d44d685651d61d29d631961ce694aa2e86aa31aae86ea1cc33531c1cc73533c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism1Modes.m7078.check models[5]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 18 33 0x1860a618861873a28528a21c302b0c14074742a7311ab9c431c60a8111d081cc40ae2cab8d2d44d685651d61d29c63171d29d631961ce694aa2e86aa1caae86ea1cc33531c1cc70ab3c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism1Modes.m2704.check models[5]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 48 0x35909688362b31c0cd763c2530694c5a6b019ac668d62a857aa166b95630791c464f11abcce8333a82a870aba12d684d6314f0a9463151d29694a62e85c073702b9d873870721cd4a3352a073b9477074ac42bb111dccab8182a0887044312a9cd46ae62b521d1da352b07a1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism1Modes.m13234.check models[5]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x8ae8633a88f1965356971ca6a1c9aa2e6b489ad7a8c14a36869c1ca72b2a032a83d6a11da847aac32ad686bc2aaf2b2c08bb02bac1abb10c6c5a8b822ee51db9622e599c0b530665c1b43074ac4067102ac41af10abc4477115ec58ab2075cc1973265ccabb4075d18cb4672d4b5352f0d59c818ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 6 0x74459d873766420ba18352a2a73⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism1Modes.m7402.check models[5]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 18 60 0x8f58a52d494bd253469710a5c459aa326b81a16868c14a33368da1a42ba9193a7072a01aa80d2ac34ad686b5a9af0aac0aeb10a6c431b16a6e445b9232e501c0b53060ac18870766c406b1029c40ab1053c4177111dc586b2073c88733043cc8ab3243cc9174073d0337462ad48d352f4d5908aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 10 0x74419d9937a069e95a7ac061c5d8a9ce2ba18cd9a3c62⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism1Modes.m7402.check models[5]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 53 0xaaf52d588d6834f41947ab5a331c148760d21d5e94e466a45a8682e41ac4343322935acce54a4f4b958d466071d8147a071eb1d88e8633a19a9769caead0aabcaeb902b2231cc8874673d48c75673062b8191d089cc231d111cc44ae2d2b9691d62d29c14a760c65273a3686a1a1b907306d4c40ab10d4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism1Modes.m1570.check models[5]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 18 60 0x5ac65a15e6ac65c0ae706adc548728c5e9587a8720ba1831960d4a871aa1cd48a9ce2ba18cd823c6594bc25356959ca6b8b9ae668590a1e868c0aa33529caca827aa11ea8e82ac1cad6a2bcacb022f0621c1d2b106bc42bb1116c457b162ac819720f5c8bc332e0cd19740f5d19cb52d4d59c818ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 2 0x506ad6958⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism1Modes.m6916.check models[5]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 18 60 0x59c19a11d68599aa34710a5ca3474419d8837664de81a7a52a0ba18ae8633668f18a52f494d1a57919711664459aa326acca308a9193a70aaa073a829ab5a1ad6a6bc2ab02bac431b16a6e445b9476e81ac4477161ac81cf221ccca1b3306cd0a73445d01cf40cdd18c75234d4b535631d5908aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 6 0x1947468431a20caab42ea11472e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism1Modes.m6916.check models[5]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0x7a871eb1982e860d4a876a22a738ae8633a08cea23c65959ca5c7598d7a65489ad2a6b589ad7a6b8ba16868c8ba36828da1a46ae9c2ca72b2a01ca827ab5a8af0aabcacb022ec1abb10c6e08bb966302d0c199706d0c4067106bc43531619c63432065c83d7322accb8340f5d18c74632d4b5018ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 6 0x5a475ab19728b1d11676541e958⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism1Modes.m1084.check models[5]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 18 60 0x748d1d90176445d9427a569ea1c82e4e1b93871761d918cd9a3c459490a5c45991166b4aa364e9193a82cea1a1a8872b5a1af0aabc84b02bac431b16a6e41cb920ee48cba06b02ccc40a71053c4177181ac60ab2073c88d322f4cc90f3245cc98b3429d01cf40cdd18ab4631d4b535631d5908aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 6 0x1a20d4cf468599aa3170529c431⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism1Modes.m1084.check models[5]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 18 33 0x269589a569d731861aa8a14a2886ea9cc30533c6a11ab9c431a887010ae04474207308474b2ae34b5135a159475874a718c5c74a758c65873a2e86aa1caa8c6ea1cc33531c2ac73533c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism1Modes.m598.check models[5]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 18 22 0x947448732a9ccb6ae51ab96d1d62b51c82a72529da31874765a73a352aa431c1e87121cc4b50121c090c4482a4daba6d1d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism1Modes.m13180.check models[5]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 38 0x4c742473122b848b329684da3136acd362a4dcb9494a60529da1476cc612d49b0726c5da0686ec9cc03533621cd9a812ae0947448732dab8dad44de856d1d720a9c94a768c65a739b52aa431bb073121cc4b53362a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism1Modes.m7348.check models[5]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 18 40 0x4a70132e091742531121a848b329474a5a136acd372e521cd494a5b52a121c84aba12d496b526c1ca9476ec0ac4abb366a728c685a104ab8251d121ccb6ae36b5137a15b475c82a72529da31969cea431bb073121cc4b53362a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism1Modes.m6862.check models[5]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 40 0x34bc145a8593225990baa333c6228d70b2d4514c565a161885c731866aa594aa2852aa9cc3028111d081cc4073102b8b2ae34b5135a159475874a718a9c63171d29d631961ce694aaa872aa31aae86ea1cc33531c1cc73533c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism1Modes.m2686.check models[5]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 18 60 0x76561e9587ac660c65875721d948a9ce33a88f1965672995226b599ae2e6baba30728c32a32b28d94a70729c2aa80cea09ea8696a1abaf0aabcacb022ec5a8b9222e598c1867062ac18c706cac4077102bc41af10d6c43d718d0c887322f0cc98332c8ccb8332f0cd1974632d4b4352d4d4bc018ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 5 0x688b5a6adc14b76441d950⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism1Modes.m2524.check models[5]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨1,
      wordBlock 18 60 0x8358a1daa88d9a3c428f58a534694d9a539495e466b4c9ad726b839ae8687a1a308a8c34a368a90aea7072a01da820ea0a6a82cea21cb10c6e48db9686e81aba20f0629c199b06cac1b470accc40bb105dc606b182ac8873322ecc8d33266ccb1332d4cd0a74073d03374631d48d352d4d5908aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 6 0x7644dd94a76569e95a7a871eb01⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism1Modes.m2524.check models[5]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 18 60 0x760c5d9727a529eb19871aa1d90876a21dab876b2235e8cea23c65949ce5356959ca6b4a9ad666b5c9ae2e8c8ba368691aba70b2a01ea827aa1a1ad6a2bcacb022ec0aeb06aee488c1b4306d4c407b102ac40af106bc435310d6c83d7221ccc98332e0ccba332ecd03d74672d4b5352f0d58c418ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 3 0x1691968475c431⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism1Modes.m1066.check models[5]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 18 60 0x8a9ce2ba18cd9a3d6294916524694d1a539495e466b4a9ae0e8da2a464ea01aa8072a031a82cea1a1a88d2c0aeb10a6e41cb920ee48cba06ae883c18470621c199b06cdc1b47101cc40bb105dc606b182ac88d3322acc90b3245cc99b32c4cd0a73445d01cf40cdd18c75234d4b535631d5908aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 9 0x1d90376445d9137a569eb0182e4e1193875722366⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism1Modes.m1066.check models[5]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 18 39 0x290aed01cca35e34bd144f5516a619ab9a10a695a0817440b328d714531861aaea9cc71a9c431a8873182a042b8207308474b2ae34b5135a159475874a718a9c631758c658739a52a8ba1aa872aa31ba8730cd4c70733c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism1Modes.m580.check models[5]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 50 0xd19a968c894e426a43a3230231d114c4aa9c2abc4b56151cc547aa5a329c033760c61c6a875725394a8076e41cc40bb105dcc8a8874a31ab8c74a433511cd447475911d660a9a11d6a8c5e94a7a8720ba18a9ce2ba1a42ba9c1cad686bc2ab02bac431c81cf221cd01cf462ad4b535631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism1Modes.m904.check models[5]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 18 49 0x3466a2aa70aaf151cb9473151ea968ca760ce1c5d875721daa94e52e41dc40bb322e6f0ab6a1c0cab8587319474874a22b50c74a433511cd447475911d660a9a11d6a8c5e94a7a8720ba18352a2a738ae8690aea7072b5a1af0aac0aeb10c72073c88734073d18ab4631d4b535631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism1Modes.m418.check models[5]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 60 0x873521d5c876521daa94bc25356959ca5c75995626a1c9ad666b8b9ae6687a1a31968da5a8076a033a81cea09ea82cea0f5a847aa1a5a8872ac32b9466e588b9662e599ba22f02d0c0b53060ac188706d6c1c5b074ac40bb106bc42af10d6c4477111ec457b182ac63433260ccba332eccd19418ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 14 0x51bc5671e625218b4b702b9c12e704d5c1ab71521d116761cdd910870b21c6a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism1Modes.m6844.check models[5]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 18 60 0x700cdc0ae710c5d1067620dd9027644dd9938464e1b91876aa527494a1a52d494e52564295e465c45991166a1c9aa0e6b5ca1e868c14a308a8c8da33368da2a80cea073b820ee481b9336e581c182b0611c199b06cac1b47074ac1d9b1053c4177111dc60ab3045cc99b3286ccc1b3366cd0a4aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 11 0xb50535d1968435a329691a5a60d6acc628318a2162c4d8b4c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism1Modes.m6844.check models[5]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 18 60 0x8457a1c65875721d9494d62535e94dc25672971d66b4b9ad726b999ae866baba302a8c1ca32b28d94a807aa035a827aa0aea82cea1a5a86aea21ca8e82e08bb9076e488b9682e5a8ba22f02c8c0b530621c18c70672c1b5b101dc40bb106bc435b18d0cc197322ecc98332d0ccb5332f0cd19418ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 13 0x13cec506ad67195ac65894a62c65c12e710c5c548728b1d11676441d958⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism1Modes.m2470.check models[5]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 18 60 0x35d29473151e454ccd5a329691a5a60d8b6170419c10d70475c429710c5d1057644dd96286e4e1c428758a1d94876aa524494d9a6b5c9ae868da2a8076a083a821aa0aea8872ac34b821ae41db90a6e48db9606e591ba06b060ac1b470accc40bb1053c41771073c606b3234ccb3332d4cd114aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 2 0x2d2a4d6f1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism1Modes.m2470.check models[5]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 37 0x26b5c28d78d2f4513d545a95940619ab9a568a35c866ab3c6a07475c431a8873182a042b8211d101ccb2ae34b5135a159475874a718a9c631758c658739a52a8ba1aa872aa31aae86ea1cc33531c1cc70ab3c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism1Modes.m526.check models[5]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 18 60 0x94bc2535694e525c72971d6635e9ad2e6b599ad726b8ba16868c0aa33528da5a807aa065a827aa0f5a8476ac32ad6a2bcacb022ec0aeb06aee41db922302c8c0b43060ac1d2b101dc407b102bc41af10aec435b111dc447b115ec81972075cc98332e0d01cf40f5d19cb52d0d4bc35631d59c818ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 8 0x62581c135765c9d9907ac661c6a8cea23c65⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism1Modes.m6682.check models[5]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 18 60 0x8f58a528694b5252f494d1a5394971166a1c9aa326acc9ae0685a1a308a8cd4a368a9193a70aaa11dad0a6b5a9b02bac429b9116e48db9336e505b960702d4c182b0611c1b470711c1d2b1053c417710aec44771629c81cf22f4cc1173244cc99b3286ccc1b3366d01cf40cdd18c752f4d5908aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 9 0x1c03376509d9937a569ea1c7ac062a738ae863c62⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism1Modes.m6682.check models[5]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 18 60 0x8352a1daa876b22a738ce8233a8971ca635e9ad666b5c9ae2e6b99a16868c8ba36868da5a42ba9c1ca72b2a01ea827aa1a1ab0cab5a8af2b2c08bb06aec431b16a2e48bb966702d4c1b5306d6c4077101ec40af102ec41af10d4c83d722f0cc98332ecd01cf40f5d18ab4672d4b535631d59c818ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 4 0x68475d1167ac660ba1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism1Modes.m850.check models[5]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism1Modes.m7078,[input0]⟩,⟨prism1Modes.m2704,[input1]⟩,⟨prism1Modes.m13234,[input2]⟩,⟨prism1Modes.m7402,[input3]⟩,⟨prism1Modes.m7402,[input4]⟩,⟨prism1Modes.m1570,[input5]⟩,⟨prism1Modes.m6916,[input6]⟩,⟨prism1Modes.m6916,[input7]⟩,⟨prism1Modes.m1084,[input8]⟩,⟨prism1Modes.m1084,[input9]⟩,⟨prism1Modes.m598,[input10]⟩,⟨prism1Modes.m13180,[input11]⟩,⟨prism1Modes.m7348,[input12]⟩,⟨prism1Modes.m6862,[input13]⟩,⟨prism1Modes.m2686,[input14]⟩,⟨prism1Modes.m2524,[input15]⟩,⟨prism1Modes.m2524,[input16]⟩,⟨prism1Modes.m1066,[input17]⟩,⟨prism1Modes.m1066,[input18]⟩,⟨prism1Modes.m580,[input19]⟩,⟨prism1Modes.m904,[input20]⟩,⟨prism1Modes.m418,[input21]⟩,⟨prism1Modes.m6844,[input22]⟩,⟨prism1Modes.m6844,[input23]⟩,⟨prism1Modes.m2470,[input24]⟩,⟨prism1Modes.m2470,[input25]⟩,⟨prism1Modes.m526,[input26]⟩,⟨prism1Modes.m6682,[input27]⟩,⟨prism1Modes.m6682,[input28]⟩,⟨prism1Modes.m850,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[5]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span7078 : prism1Modes.m7078.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span2704 : prism1Modes.m2704.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span13234 : prism1Modes.m13234.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span7402 : prism1Modes.m7402.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span1570 : prism1Modes.m1570.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span6916 : prism1Modes.m6916.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span1084 : prism1Modes.m1084.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span598 : prism1Modes.m598.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span13180 : prism1Modes.m13180.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span7348 : prism1Modes.m7348.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span6862 : prism1Modes.m6862.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span2686 : prism1Modes.m2686.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span2524 : prism1Modes.m2524.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input15 verified15).append (ModeRow.Span.leaf input16 verified16))

theorem span1066 : prism1Modes.m1066.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span580 : prism1Modes.m580.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span904 : prism1Modes.m904.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span418 : prism1Modes.m418.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span6844 : prism1Modes.m6844.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span2470 : prism1Modes.m2470.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span526 : prism1Modes.m526.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span6682 : prism1Modes.m6682.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span850 : prism1Modes.m850.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.prism1Rows5
