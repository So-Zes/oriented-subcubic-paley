module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.prism0Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism0 elementary gate -/

namespace Seven.GateBits.prism0Rows3

def input0 : Chunk := ⟨0,
      wordBlock 18 51 0x291e10aac856332b38d4ce3558d099545e5538ce59e55d11180d8e5d6397646639598e8a848cb82331635c98d7306220d8d04ce698d5e74c826569a1eaee8b4c2b2b58cd0d1373453ba252b398363615318563730ae179598532674ca0e5683a2a98d6a81eaa0d704cec2347141ec50af1a1e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism0Modes.m2764.check models[4]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 18 50 0x74446e08ccc189b9616ec0ad594b720762cad9910048c0244494ab25b549b5e4a3d5291e6c531b8356ed8a4275936aed1a2b507b60d1d88ac854c2158ccace39d3108ce42345099545e555cd16a079a83578532036380e5603a28b58e3ba2a507a942bac68acc2bc98d7422bd08d750d1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism0Modes.m8920.check models[4]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 50 0x6c40a4c70b42076044024440995252ac9b5e4a0d5291e6c589b1636e8adbb63909d64c2bb4656d435b7646dd95d833b621ed987b66ce21338854c2158ccace39d3108d1426551795573459a1e6a079a83578532036380e5603a28b58e3ba2a507a942bac68acc2bc98d7422bd08d750d1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism0Modes.m7462.check models[4]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 44 0x12300911252ad291e6c58db82b6e0d5b9636e8adbb63909d6434c92d3a4d4cb4646d195b468ad41eb5656dc35b765760ccd833b60d1d887b62ced9b3884ce21530856332b38e74c42345099545e555cd166879a83580d8e039580e8a2d638ee8b2635⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism0Modes.m3088.check models[4]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 18 53 0x2e1a2c233b3062cc3449ad66c409b1616e585bb0290d2ed081b4652d594b70cedc81d811360cad8b2b664400988031501230048e024440915252ac96d526d7926f54a4792da36c531b162909d64b4e936aed191b468ad41ed833360d1d88ac84ce21530cace423451795573459a1e6a07a03638b58e942b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism0Modes.m2602.check models[4]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 48 0x6c40a4c70b4206d594d811362ca009880463012300911252ac9ad126d7926f549e89291e6c589b1636ed8e4275935324dabb4646d195b5656dd95d833360ced887b66ce21338854c32b38e74c42345179557345a81e6a0d5e14c80d8e03a28b58e3ba2a507ab1a2d08d750d1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism0Modes.m1144.check models[4]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 18 45 0x2e41ecc18b322b2e980d446351d138854e2a5668872b29d0f297442630398c6aad61b85671794cc6b0a675532ad668c86c7a5d11298d4bba2530ad674c8687a5cd105078142b0a0782835108ac423562339cace74346854ca158ead63b85330395c5e5731a2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism0Modes.m13402.check models[4]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 18 60 0x86e8a1d599511a5c81973465d4b975665d9198566628598e8a664499d326a46a0e56842ea122e848ca2696a635a9e96a81eaa0d6ac19b8232e1a2b86b2e21db907b0235c098b0263c099702d5c0d8f04cec233b08d1c235b142ec535b1644c5b571ad6cc18b30f2cc40b322bce0bb3846ce918d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 12 0x62539ca327352dd11174531d4337540dd8357740e15ac85e5617ac⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism0Modes.m9028.check models[4]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 18 60 0x85e561aa886d621b5a86d7a5194951d25cd19758e614c98a3662ca98d8e63a299d328593a22368995a3222a635aa07aa835ab0aeaca9ab682ada1ab68ee0a9b846ae194b907b022bc08d702cdc0d8f0466c19830866c233b10d1c507b1660c59c31718c687b3029cc32b30d1ce19b3a60ce99815130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 7 0x1896672c69cb4a74469d1617544dd835⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism0Modes.m9028.check models[4]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 18 47 0x14ace744461795a1232a835c098b3062cc8ac148c0a444426229b54bb5e352ad391e59bd5c36372d89cd63750addc2b976ae6275a9e56ad91b88d6e635c5b33381ece878a74c2eb38d54c4e655679562079883572879d14c86e8a5d6398e8a842bab0aee1a2c08d730d1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism0Modes.m4654.check models[4]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 18 42 0x39a315d118e98b4275d0bd4151e0a478427510aacb5632ee88cace39d314c2b536ad66cc59d3168ce62445894e66879a81e70531d111760d603638687a1b5e8b58e5d91a123285a3a50aea1a2ab68ecc2bb8232e41ec0b572635cc18b322b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism0Modes.m6679.check models[4]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 18 47 0x20395b30aee08cc5b572635cc188a6702e918ba6635118d4744e20538854e2a54ca872b29caf286c62630398c68a675532ad668c86c7a5d11298d4bba2530ad674c626561a1e97344141e0a0d4422b6233988d172b39d0d1a15328563ab58ee14cc0e5703a2c5e5731a2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism0Modes.m13240.check models[4]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 60 0x5a33989116245989a566879a8356a565c14c72c09d03274445d14c78531e15980e561a4686b5a1ba28b5663ba2971ce5c819758e5d9198876624398a1663a5a10ce848ba123285aca507a95acac68ae08cb840ae1a2c098b0263c099702f2c43472635cc18b30d1cc3cb422bd0bcb50d1d43c8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 8 0x2158cd563423593906533455d0359b31671d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism0Modes.m8866.check models[4]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 18 60 0x80d8e1a7086aa21b5e86e421ba28b1c22d618e9823a668ee8a5cd198b2a634a98d8e639598e8a841ea119a848ea133a8593a507aac70ab2a6ada3ac68acc2bb3222e08cb82a6e11ab8653022bc08d70262c0c4f1635c59831674c5b571718c99d33074cc32b30d1cc587422bd0b2b5074d434415130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 11 0x1674c6a079a83572a21cb1a72d39d11174469d16174651e11a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism0Modes.m8866.check models[4]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 60 0x6a079a95970531ca3372d2dd0447440dd1117840a036380e8a1a2e86b5a1b5986eb21d598e91a5c73976465d959890a624698a16848ba1232848ea50ba95aca868aada5ac68ab1acb30cee08cc098b0263c099702d6c58b316d1c5b5716d6c98d7302ecc18b3081cc40b4233d08d742f2d43c8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 15 0xd4813521939054e4194d4b536b15d035987566cc59b39671d624458915625399a2e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism0Modes.m7408.check models[4]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 18 60 0x70531ca2b72aa1cb4e740d5d0747444dd19480d8e03a28687a1aa886d6a2d618e9823a668ee8a5cd197656628d98b2a634ca119a848ca133a8c88a50ae9594a868aac35ab462ada2b806ae01eb8232e41ec0b570363c434716d0c5b5316d5c5c632670cc0a73066cc2a73161d08af42cad434415130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 9 0x631a2ed98d594536a14dab59d3168ce62655a835⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism0Modes.m7408.check models[4]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 18 60 0x59e9567ac5a339891162459a81e6a0d5a95972c09cb4c74445d14c8691a1b5986e8a1bac8e91a3ba29752e5d6397646639598e8a841ea10ba848ba123285aca507a942bab076ada5ac206cc2bb30cee08cb868ae1acc08cf0262c0997162cc5b4716d6c98d73062cc347422bd0bcb5044d4344d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 3 0xd685536b16795⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism0Modes.m3034.check models[4]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 18 60 0x72d39d11a74531d1618699a1b5e86ea22c708e9823ba29764e5d9498d32636398e56842ba1232848ea3222941ea50ae9594a868aaca8ab2a6ada1ab68ecc2bb806ae08cb82a6e41ec0b570660c43471635c59c31674c5b4316d4c5b572674cc0a7302bcc19b3074cc32b322bd08af42cad434415130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 10 0x536a1671a62455a81e6a0d5a96172879cb1a72d21cb4c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism0Modes.m3034.check models[4]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 18 60 0x70d2dcb4e7352dd4337540ddc337740de102856b217ac86b5a1d598ee8a5044951125cd19890a624599912674ca0e8a848ba1232848ea168e95aca868aa635a9e96a835ac6b2cc33b840ae285c098b0263c099704d6c234708d6c50bb16d5c68bb1ad6cc18b3081ce0bb3a46d08d742f2d43c8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 8 0x58c0d664459b31674c6153189116a565c14c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism0Modes.m6922.check models[4]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 18 60 0x72aa1cb4a72d39cc2b740d1d513760d5dd1385e561b5a86d7a2c708b5863a66946525594976425d9398a3662caa0e8a84cea2236a635aa07aac70ab682ada1ab68eb0a9b30aecca9b8232e11ab9a230313c119b141ec50af16d4c5b571718c687b2674cc0a73161cc8af3866ce99b4235d0b2815130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 6 0x59d3168ce62c419b1a708adc235⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism0Modes.m6922.check models[4]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 60 0x85eb21b5e8b5663ba2941125d4b9758e5d9198566624599912674c9a91a83a2a122e848ea16b28995a269695aca868aa7a5aa0d6ac81ac6b2cc2bb8232e1a2b8876e285b9a170262c098f0265c0b5702f2c135b08cec2347142bc591316d5c68bb1ad6cc18b30d1ce0bb3846ce91b42f2d4344d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 10 0x62445891662539895972c09cd4b7540ddc337740de159⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism0Modes.m2548.check models[4]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 18 60 0x7744de11a78532179586d621b5a86d7a2c608e99a50749465254749758e614c98e5663a299d32848ea22368995a3222941ea868aa635aa0d6aca8b30aee01ab82a6e194b8a370262c0b570466c19830866c50af1635c59d316d0c5b5316d5c687b2635cc0a730cacc3473866ce983422bd08d415130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 6 0x72d21cb4a72d39d1617544dd835⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism0Modes.m2548.check models[4]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 58 0x6c409b1616e0b9bb02b4206d194b50ced594d811360cad887762cad9877664401338054c0158c08d1024440995252ac955e25e549a1e26d79263549bd5281e4a3d5291e4b58db1626c689bba2909d643ab92b3a4b4e930ae4dabb4646dcd1d8333614c21338cace39d3108ce45e555cd166879a81e80d8e2d638ee8a941eac68b2635⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism0Modes.m6760.check models[4]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 18 46 0x6c409b961b4206d594d811362ca252ac9ad149e89291e4b689b1636ed8e427590d324b4c93532d195b7646dd95d833b66ccd9b3884ce21530cace39d3108d1426551795573459a1e6a079a83578532036380e8a2d638ee8a942bac68acc2bc98d7422bd08d750d1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism0Modes.m928.check models[4]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 18 55 0x1b1026c585b9616ec0a4a709352ed081b4652d594b70cedc81d811360cad887762cad987402620118c048c0123809110245494ab2557896d526d7926f54a3d5291e4b68db1626ed8a427590eae4b4e936ac84ce21530cace39d3108d145e555cd166879a81e6a0d603958b58e3ba2a507a942bb30af2635d08af4235⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism0Modes.m442.check models[4]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 18 29 0xb56359d3168ce6265653959734684cec0d8c141e0a0d4422b2958d48ce62345c83572b3a1395a068a854ca907aad63b853303a2c48af1795cc689c8cea958f1395⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism0Modes.m13186.check models[4]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 52 0x4c682474122a4b6a85b461db0276c425a709b566ec81bb2233644cd98012ab04c54246309478487512238a4ce29530b74c36b3949955b345811172079c94e7687a136396e8aa5a3bb0af0062c48d712d5cd8d4b5635a339d83594e56e41ecc8aca56352339814c720d61395a068aa41ec0347122b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism0Modes.m8812.check models[4]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 18 47 0x25d91a133aada3b30af0363c5b57263504c4c246612234b6852daa0daf25b40d6d1876c09db10969c26d59bb206ec88cd913366004aac251e121d5811160689c94ea023300622d58d68ce70531d83594e56a1a2c4344a56352339814c720d61395a068aa41ec0347122b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism0Modes.m6706.check models[4]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 18 49 0x23ba2a265704ce10a28ba823534cd4f34e6b94ccb533cd670462535ca2874411d11486e5a5c4198d36635da169aac18ab0c2e082b822b02d3c58a33041cc18414ab0547828750a478427510aaca6f52ed894dab59b31891162455cb4e97646848ca123aada3b82330262c098f16d5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism0Modes.m2530.check models[4]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 18 36 0xa478427510aaccace45e5566cc624459a1e6a0d5cb4e74445e14c80e562d6397646848ca123a85a3a507a942bb30aee08cc098f2635cc18b422bd08d4026201230088e024440915252ac9b5e6ed8add91⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism0Modes.m2368.check models[4]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism0Modes.m2764,[input0]⟩,⟨prism0Modes.m8920,[input1]⟩,⟨prism0Modes.m7462,[input2]⟩,⟨prism0Modes.m3088,[input3]⟩,⟨prism0Modes.m2602,[input4]⟩,⟨prism0Modes.m1144,[input5]⟩,⟨prism0Modes.m13402,[input6]⟩,⟨prism0Modes.m9028,[input7]⟩,⟨prism0Modes.m9028,[input8]⟩,⟨prism0Modes.m4654,[input9]⟩,⟨prism0Modes.m6679,[input10]⟩,⟨prism0Modes.m13240,[input11]⟩,⟨prism0Modes.m8866,[input12]⟩,⟨prism0Modes.m8866,[input13]⟩,⟨prism0Modes.m7408,[input14]⟩,⟨prism0Modes.m7408,[input15]⟩,⟨prism0Modes.m3034,[input16]⟩,⟨prism0Modes.m3034,[input17]⟩,⟨prism0Modes.m6922,[input18]⟩,⟨prism0Modes.m6922,[input19]⟩,⟨prism0Modes.m2548,[input20]⟩,⟨prism0Modes.m2548,[input21]⟩,⟨prism0Modes.m6760,[input22]⟩,⟨prism0Modes.m928,[input23]⟩,⟨prism0Modes.m442,[input24]⟩,⟨prism0Modes.m13186,[input25]⟩,⟨prism0Modes.m8812,[input26]⟩,⟨prism0Modes.m6706,[input27]⟩,⟨prism0Modes.m2530,[input28]⟩,⟨prism0Modes.m2368,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[4]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span2764 : prism0Modes.m2764.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span8920 : prism0Modes.m8920.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span7462 : prism0Modes.m7462.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span3088 : prism0Modes.m3088.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span2602 : prism0Modes.m2602.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span1144 : prism0Modes.m1144.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span13402 : prism0Modes.m13402.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span9028 : prism0Modes.m9028.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span4654 : prism0Modes.m4654.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span6679 : prism0Modes.m6679.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span13240 : prism0Modes.m13240.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span8866 : prism0Modes.m8866.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span7408 : prism0Modes.m7408.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span3034 : prism0Modes.m3034.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span6922 : prism0Modes.m6922.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span2548 : prism0Modes.m2548.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span6760 : prism0Modes.m6760.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span928 : prism0Modes.m928.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span442 : prism0Modes.m442.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span13186 : prism0Modes.m13186.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span8812 : prism0Modes.m8812.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span6706 : prism0Modes.m6706.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span2530 : prism0Modes.m2530.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span2368 : prism0Modes.m2368.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.prism0Rows3
