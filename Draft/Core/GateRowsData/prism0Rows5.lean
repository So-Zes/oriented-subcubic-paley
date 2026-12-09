module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.prism0Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism0 elementary gate -/

namespace Seven.GateBits.prism0Rows5

def input0 : Chunk := ⟨0,
      wordBlock 18 60 0xc158f0ace0a198428d2eaa0d4d64e69567187440a634ba165330440517828b510ad4432b29ad4bba2534ad674c70531d8358697a5cd1a868ae41ec4347322b2cd8d64ce61d31c74c758d61995966568ba2aae8aea1ec70af1cd1cf0acd0d13734531a24ee89854c6158dc22b730ae614c99d328395a0e8a8995a98d6a81ec2347141ec50af1a1e ++
      wordBlock 18 6 0xaa69714d6ce11b38666358e8795⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism0Modes.m7078.check models[4]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 18 60 0x75532554c99532a3a2c634738d10544c428d2eaa0d4d64e69567187440a5c7098d2ee081cc110a6b54e3454d2b8697aa1a2c4344a3632cd8d64ce61d31c63571d31d635a2e8aaba2ba87b0cd1c73473c2b2b58cd0d13734531a24ee89854c6158dc22b708d5cc2b85e56614c99d328395a0e8a8995a98d6a81eaa0d704cec233b08d1c507b1a1e ++
      wordBlock 18 2 0x58e89c54c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism0Modes.m2704.check models[4]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 60 0x21338854c29ad4cace42345099545e554d2b66879c14c7853203638697a2d6397546858ca868ab1a2b30aee41ec0b8b10d1c98d7322bd4344a660299d0ba663511938854e2a54c88532a5668d86c421b1a9740e5d1398c0e631aab564a635530ae1a1ec0d8c141e0a0d4422b6233988d172b39d0d1a15328563ab58ee14cc0e5703a2c5e5731a2 ++
      wordBlock 18 3 0x1d102b82073044⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism0Modes.m13234.check models[4]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x534cd5cd159b39670259e15679d5a339882562545a81e6a565ca3372d2dd08178566034b80e5603a28697a1a6e86b5a3a46972065d4397656638298e76840ba105a858ca1656942ba56b2ac35ab696b1acb807ae085b860b020bc0b5b02e2c0d2f162ec59b316d1c5b5b2635cc0af3102d0bc8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 4 0x2ed8cd5734e3b94d2b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism0Modes.m7402.check models[4]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 18 60 0x66c69a835729c1cb0a72cc1d035741d1d194869a21b9486e6a2c608ee8a5cd198a3662ca98d32840ea108e8426a1222848da3222941eab08eac98ab286ad18b30aecca8b807ae11ab866b0213c088f0266c198310d1c58571654c59a316a8c5c432670c99d330a9cc3873161d08af4235d0b2815130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 10 0x29c60bba232b29171045e5139a2534c1674c6244d8b10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism0Modes.m7402.check models[4]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 57 0x2848dc099b02d6c5b5815130a198428d2eaa139a5971c2634b21530e74c4234588156a079c14c80e8a1a5ea103a942bb30af0223c98d7423505468ba85353c939ac59c0e5c4698d66e088cc180d4d14e68966ce6258dca2b72d31d035a1656ac35ab68ae01ec0b3b16d1cc0aca76353339894c728d61b95a168aac1ec0b47162b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism0Modes.m1570.check models[4]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 18 60 0x4ec094af2534ad630359e1568ce6158d8816620959a2e72cc9cd4b7540ddc337856615ac85e561a5e869ba5446972065d4398e766644a0e5683a5a105a8423a269695aca98d6a9a5ab266b081b840ae18cb8877020bc133b08cec235b142ec59b31a2ec98773081cc40b382ece91b4235d43c8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 3 0xad63355cd38ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism0Modes.m6916.check models[4]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 18 60 0x7544dd8357744de11a7853203a2869a21b9a8b1822d638e99a3ba2941d2547497346614c98b2a674ca0e8a840ea109a888da26569594a98d6a835ab262b1a2b32a6e0cab8632e68dc08570313c2347142bc59531658c59a316a8c687b2635c99832674cc2a730e2cc5873866ce99b422bd434415130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 12 0x534214d305744d882666879a961708d5caa872c29cb30730add154⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism0Modes.m6916.check models[4]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0x7853217958695a1b5986eb22d599511254469750e5d51975ce5d9598112615998e76664499d328395a0e8a840ba16328995a56b2a1a2a9876a7a5aa07aac35ab266ada2ac206e01eb8632e21db9a17020bc089702d6c135b08d1c50bb162ec59b330e2ce0bb3846ce8bb3a46d08d742f2d4110d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 9 0x1679d6153185636209589516a565ca337352ddc33⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism0Modes.m1084.check models[4]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 18 60 0x760d5dd137846a1795869421a688b5863ba2951d25c749754e614c98e36639a99d328423a109a8595a22368c88a50aea1a2a98d6a835ab262aca1ab2c2ada2b30aecca8b807ae18cb9a3702cec119b0660c219b08d1c4347142bc58571654c59a31a1ec99d33066cc3a73866ce99b42cad434415130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 9 0x631a58c699b1a6a585c23572c29cb30740d5d513⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism0Modes.m1084.check models[4]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 18 58 0x10a34baa83535939a559c62634b21530cace4234517955734568ce66879e14c80e8a2d6394e56b1a2b30af10d1c58572635d08ac83632cd8d04ce59339874c698d5c63571d31d63579d320995866565995a2e8a9a1eaa87aaba2aee8aea1ec33471c2bcf0af5cd12b58cd0d13734531a24ee898563708ae614c99d328395a0e8aa835⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism0Modes.m598.check models[4]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 18 31 0xb6445b2056c8884c6a5b0296c40b5632ee89674c97346a1a2c4345d8d152339814c62345cace84e56854cab58ee14cc0e5703a2c5e54122b09078483560346a563c068b1395⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism0Modes.m13180.check models[4]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 56 0x3535939a598d2cbba259d31899572839cb4c740d61a5e973465d95a103aac23ab0d6ada2b807b0223c585716d1cc0ac131304c682466091d048a92da14b6a836bc96d0376c09db109691a5a70bb206ec88cd913366004cac245e36b4537a27203a6d4ca0655c14ca8688a56352339814c720d61395a068aa41ec0347122b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism0Modes.m7348.check models[4]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 18 58 0x722a6a474c4c69c54ca8e8b18d13535939a598d2cdcd14ee894d2b6153188157283a17958697a674ca103aa835ab08f0215c088f161504c4c131a0919824741223448a92da14b6a84deb16d035b461db0276c425a469b566ec81bb2233644cd980132b0917848b570532e41ecc8aca56352339814c720d61395a068aa41ec0347122b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism0Modes.m6862.check models[4]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 60 0xb820730440517814ab05478152b0a17828750a478427510aac42b510caca6b529bd4a74c2ed88d54c4e33938d14e6554dab62055891162539ca0e72d39d111745321b5e86e8a5d9198d8e63a2a108e848cab08ee08cb868b0215c098b1615c5b5730d12b58cd0d13734531a24ee894ace708d5cc2b85e56614c99d32a635aa07b08cec50af1a1e ++
      wordBlock 18 7 0x338662eaa0d4d64e6956718971c2634b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism0Modes.m2686.check models[4]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 18 60 0x85eb21a56869ba1b5e8b56650449511a5d7397646624298e0a639d98e8a664499d3283a5a108e842ea10ce848ba123a858ca265695aca9876a835ab066ac99b8066e08cb8612e1a2b8a170262c099702d5c0b8b02f2c535b1615c58b316d5cc18b30e2ce11b3a2ed08af4233d08d742f2d43c8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 9 0x167ac7352dd1117540ddc3378409e15980d8e0395⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism0Modes.m2524.check models[4]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨1,
      wordBlock 18 60 0x77441dd13785321a6886d6a1b9a8e99a3ba2941d2634a98d6a638d98e56674ca123285a3a22368995a507aa635aa07aac98ab286aca9ab686cc2bb3222cca8b32a6e08cb86330215c08af02cdc0b570466c133b142bc59531668c59d316d0c5b571a1ec99832674cc0a73074ce99b422bd08d415130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 6 0x72cc1cb4872d39d11a745d1d513⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism0Modes.m2524.check models[4]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 18 60 0x74445d14478531e15985e5617ac86d7a2d598ee8a5c44975065d739764662429891a638298e766644a0e8a840ea122e848ca123a85a5a2656a635aa076a81eab0d6ada5b30aecc33b8612e18cc088f0262c2347142bc587b166cc687b3062cc30730e2ce0bb3846ce8bb4233d0bcb50d1d43c8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 4 0x708d5cb4b72d31d035⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism0Modes.m1066.check models[4]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 18 60 0x78532039580e8a1b9a86ea22c708b58e3a668ee8a5074971d25d5398d6a638d98e6a674ca108e8426a164e8995a98d6a81eaa0d6ac98ab286ada3ac2a6cc2bb32a2cca9b807ae19ab9a23020dc084f0215c119b08d1c50af1654c59a316d0c5b571a1ecc38b30e9ce9833a66d08af42cad434415130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 3 0x1a83572839e11a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism0Modes.m1066.check models[4]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 18 57 0x228752eaa0d4d64e6956718971c2634b052ac151e0a1d4291e109d442ab10caca6b529bd4e74c423454d2b536add11180e8a1a5e86d7a5d91a1232e08cc098b306220d8d04ce698d60995aee8b5cd12b58cd0d13734531a24ee894ace60d8d854c6158dcc2b85e56614c99d328395a0e8aa635aa07b08cec2347141ec50af1a1e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism0Modes.m580.check models[4]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 56 0x26aa127186e5864c709352ed594b72076044d8b2b664400988046301230088e024440915252ac955e25b549ad126d7926f549e8928f54a47929a24b689b02b6c589b1636e0adb9636e8adbb63909d6434c90eae4d4cb4646d195b50d6dc35b7657601ed833360ced987b66ce32b38e74c4265517956687a03a28b58e3ba2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism0Modes.m904.check models[4]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 18 52 0x72d39cc2b74446a635ab68ee08cc5b571a1ecc18896a84b461b1026e5864a70b4206d594b720762cad991002620098c048c024440915252ac9b5e49bd5291e909d64dabb764760cc2158ccace39d3108d145e555cd166879a81e6a0d5e14c80e5603a28b58e3ba2a50aeb1a2b30af2635d08d750d1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism0Modes.m418.check models[4]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 60 0x6245989957352dd1117540e179585eb21a5e875665c43971ce5cd1975065d7397646615998876638298e766644a0e568416a1232848ea98d6a7a5aa076a81eaa0d6ac99b8232e102b8612e18cb8876e285b907b020bc098b0263c099708d1c4347142bc6b5b3062cc30b30e2cc8af3846ce8b8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 6 0x50bc966cc59c75679d6158d8911⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism0Modes.m6844.check models[4]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 18 60 0x86d6a1b5e86e6a1ba8941d25194951d25cd19754e62ca98d6a638d99d3283a2a103a8413a22368995a3222a1a2a98d6a81eaa0d6ac23ab1c2ac98ab286ada1b806ae11ab862ae688c08570223c098b02d5c0c4f0363c119b10d1c50af1654c59631668c5b4316d5cc2a730e2cc3a73866ce98015130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 10 0x62235c22b72d29cb4e740d1d835774421a6886aa21b58⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism0Modes.m6844.check models[4]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 18 60 0x875665446975665d7397646615998e7663a599912674ca0e8a8416a10ae842ea10ce848ca123a85aca2656a61da98d6a7a5aa07aa835b8232e18cb868ae1acb8876e285c082f0225c08cf0262c099702d5c0bcb08d1c50af14d6c59131a1ec68bb3042cc18b30e2cc3cb322bce0bb3846ce918d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 8 0x5a339d11174545dd03856b2179585eb21a6e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism0Modes.m2470.check models[4]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 18 60 0x74445d11a74531d513869421b5886d6a1b5e86e6a5074951d25c609758e614c98e5663a2a107a842ba168e888da3222a635aa07aa835ab262aca1ab682ada3b82a6e18cb8a36e688c084f022bc098b02cdc0b570466c2347142bc58d71654c59a316d5cc0a730d1cc38730e2cc3a7322bce98015130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 5 0x1679572c69cb3072d21cc2b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism0Modes.m2470.check models[4]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 56 0x961d41b1e099d44cab2eaa0d4d64e6956718971c2634b0517814ab0a1d428b50a478427510aac432b29bd54dab6203989118697a848cc08570262cc189c635758d61995aa87aaba2ba87b1c2bcf0acad6334344dcd14c6893ba252b39836361531c235730ae179598532674ca0e5683a2a98d6a81ec233b08d1c50af1a1e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism0Modes.m526.check models[4]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 18 60 0x625399a2e6a0d5a95972cc9d11174505d1517856603638695a1a5e875663a468ee8a5c33971ce5c8197646621d98916628598e0a639da105a848ca123a858ca50ba95acac68ab1acb30cee18cc082f0223c098b0263c099702e2c0d2f162cc5b57261dc98d73042cc18b30e2d0bcb5044d43c8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 10 0x534ad5d0359911671d59e11679d5a3398911624558916⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism0Modes.m6682.check models[4]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 18 60 0x869421b5886d6a1b5e86e421ba88b1823a668ee8a5cd19764e62ca98d6a638d98e6a8413a109a848ca123a84cea164e85a3a507a942bab08eac70ab262ada3ac2a6b1a2b32a6e01ab8232e11ab866b020dc58571668c5b5316d5c5c431718c98d72674cc18b30a9cc38b30e9d08af4235d0b2815130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 14 0x62455a81e72aa1cb3072d39d034741d1d11174551d194760d5e11a785320363⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism0Modes.m6682.check models[4]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 18 60 0x62459a8356a565ca3372cc9d14474545e15986d661b5e875663a468ee8a5395975ce5d919890a634c98e0a639da103a8416a108e848ba1232848ea1632942ba56b2ac19b30aee01db8232e18cc088f0262c098f0265c0b8b10d1c58bb166cc5b472635cc0bb3062cc30730e2d08af4235d0bc8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 6 0x5740d678559e31679d5a3398911⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism0Modes.m850.check models[4]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism0Modes.m7078,[input0]⟩,⟨prism0Modes.m2704,[input1]⟩,⟨prism0Modes.m13234,[input2]⟩,⟨prism0Modes.m7402,[input3]⟩,⟨prism0Modes.m7402,[input4]⟩,⟨prism0Modes.m1570,[input5]⟩,⟨prism0Modes.m6916,[input6]⟩,⟨prism0Modes.m6916,[input7]⟩,⟨prism0Modes.m1084,[input8]⟩,⟨prism0Modes.m1084,[input9]⟩,⟨prism0Modes.m598,[input10]⟩,⟨prism0Modes.m13180,[input11]⟩,⟨prism0Modes.m7348,[input12]⟩,⟨prism0Modes.m6862,[input13]⟩,⟨prism0Modes.m2686,[input14]⟩,⟨prism0Modes.m2524,[input15]⟩,⟨prism0Modes.m2524,[input16]⟩,⟨prism0Modes.m1066,[input17]⟩,⟨prism0Modes.m1066,[input18]⟩,⟨prism0Modes.m580,[input19]⟩,⟨prism0Modes.m904,[input20]⟩,⟨prism0Modes.m418,[input21]⟩,⟨prism0Modes.m6844,[input22]⟩,⟨prism0Modes.m6844,[input23]⟩,⟨prism0Modes.m2470,[input24]⟩,⟨prism0Modes.m2470,[input25]⟩,⟨prism0Modes.m526,[input26]⟩,⟨prism0Modes.m6682,[input27]⟩,⟨prism0Modes.m6682,[input28]⟩,⟨prism0Modes.m850,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[4]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span7078 : prism0Modes.m7078.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span2704 : prism0Modes.m2704.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span13234 : prism0Modes.m13234.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span7402 : prism0Modes.m7402.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span1570 : prism0Modes.m1570.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span6916 : prism0Modes.m6916.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span1084 : prism0Modes.m1084.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span598 : prism0Modes.m598.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span13180 : prism0Modes.m13180.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span7348 : prism0Modes.m7348.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span6862 : prism0Modes.m6862.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span2686 : prism0Modes.m2686.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span2524 : prism0Modes.m2524.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input15 verified15).append (ModeRow.Span.leaf input16 verified16))

theorem span1066 : prism0Modes.m1066.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span580 : prism0Modes.m580.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span904 : prism0Modes.m904.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span418 : prism0Modes.m418.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span6844 : prism0Modes.m6844.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span2470 : prism0Modes.m2470.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span526 : prism0Modes.m526.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span6682 : prism0Modes.m6682.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span850 : prism0Modes.m850.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.prism0Rows5
