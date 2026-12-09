module

public import Draft.Core.GateRowsData.Suffix0222
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.prism0Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism0 elementary gate -/

namespace Seven.GateBits.prism0Rows2

def input0 : Chunk := ⟨0,
      wordBlock 18 59 0x139204e489cb1a74469e11a941d25474971d2624898932624e999328490a12568891a2256aca9ac2a6cca9b8246e0a9c0923024cc093b044cc113b084ec59d32674cc1333074d41d0145e054ac285e0a2d442b510caca6a029ad4baa02eb894d08534ad670859e31895172c21d151869421a5e971425d51a1632aca0b863302e2c594330e2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism0Modes.m3246.check models[4]! input0 = true := by decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 18 36 0xa12430248054ac28b510caca6a029ad4bae2534214d2b59e31895172c21d151869421a5e971425d51a1632aca0b863302e2c594330e229d8cba85533396703744421b959711ae088cc180151a0a1d042a9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism0Modes.m1788.check models[4]! input1 = true := by decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 18 19 0x1bb22b7247664c25dad2cde6e5b2436992ed6d5b2d8b64029101488084c26a5527236c4824c4eb42436048⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism0Modes.m1626.check models[4]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x72939cb1a74245d11a7448a5074951d25c4898132664c9a93a8295a113a8523a22568c91ab2a6ad23b8132e091b82a6e11ac0a570323c113b064cc213b1674c5a57304ccc1d330a9cc488145e054ac285e0a2d442b510caca6a029ad4baa02eb894d08534ad670859e31895172c21d151869421a5e971425d51a1632aca0b863302e2c594330e2 ++
      wordBlock 18 14 0xaa6d714dec6b7b316cce91b3ae20548c28a910c68b8a958c698523622558b22⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism0Modes.m9024.check models[4]! input3 = true := by decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x941d25c7497246624e999226a489a93a8491a12568523a22468895a32428c91ab482ad23b8132e11ac0923024cc093b0295c0c8b0323c1133044ec1923064cc213b1690c5a5730a9cc488145e054ac285e0a2d442b510caca6a029ad4baa02eb894d08534ad670859e31895172c21d151869421a5e971425d51a1632aca0b863302e2c594330e2 ++
      wordBlock 18 9 0xbb2259c69852362489892362c818b2272939d091⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism0Modes.m7566.check models[4]! input4 = true := by decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 18 58 0x4f48d631a62c89cb1a7446a5074951d25c7498922624c9a93a8295a12468495a22468895a32428c91ab2a6e091b82a7024cc093b044cc113b0648c1933084ec59d3304ccc1d0145e054ac285e0a2d442b510caca6a029ad4baa02eb894d08534ad670859e31895172c21d151869421a5e971425d51a1632aca0b863302e2c594330e2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism0Modes.m3192.check models[4]! input5 = true := by decide +kernel

def input6 : Chunk := ⟨0,
      wordBlock 18 46 0xc6b7b38462c2a4d0913724531224ec89611a58c6983236148e5074951d2604c999328295a2257044ec2138145e054ac285e0a2d442b510caca6a029ad4baa02eb894d08534ad670859e31895172c21d151869421a5e971425d51a1632aca0b863302e2c594330e2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism0Modes.m2706.check models[4]! input6 = true := by decide +kernel

def input7 : Chunk := ⟨0,
      wordBlock 18 60 0x741d1e11a971d25c9198932624e9a9226a4ea12428491a12568523a32428c91ab482ad23ac2a6cca9b846b0248c0933024ec0a570322c0c8f0648c19331690c5a572674cc2a73122d41d0145e054ac285e0a2d442b510caca6a029ad4baa02eb894d08534ad670859e31895172c21d151869421a5e971425d51a1632aca0b863302e2c594330e2 ++
      wordBlock 18 17 0x316dec5db3304611130547418c68bb2235244d4954e489392359c6989206248d8b2062c899b1a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism0Modes.m7404.check models[4]! input7 = true := by decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 18 32 0xa1257024e29ad4bae2534ad670859e31895172c21d151869421a5e971425d51a1632aca0b863302e2c594330e229d8cba85533396703744421b959711ae088cc180151a0a1d042a9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism0Modes.m1572.check models[4]! input8 = true := by decide +kernel

def input9 : Chunk := ⟨0,
      wordBlock 18 60 0x62c899b1a7846a5074951d25c7498132624898932624e999226a489a93a8295a12428491a12568891a22568c90a3246b0a9b32a70248c0933024ec1133044ec1923064cc213b2674d41d0145e054ac285e0a2d442b510caca6a029ad4baa02eb894d08534ad670859e31895172c21d151869421a5e971425d51a1632aca0b863302e2c594330e2 ++
      wordBlock 18 9 0x33ae235244d49535a5539224e48d3d23624898923⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism0Modes.m1086.check models[4]! input9 = true := by decide +kernel

def input10 : Chunk := ⟨0,
      wordBlock 18 34 0x29378b6852da80b76c526d56cd95b40d6d0860545c96976c42136b84e565a46969425bb2a0632a5b4bb22300e2c4b6b366004a54131a091d025231213848a936a4137206048a6c48a0247004c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism0Modes.m7350.check models[4]! input10 = true := by decide +kernel

def input11 : Chunk := ⟨0,
      wordBlock 18 33 0xa4de2da8148ce526d56cd95b40d6d0860545c96976c42136b84e565a46969425bb2a0632a5b4bb22300e2c4b6b366004a54131a091d025231213848a936a4137206048a6c48a0247004c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism0Modes.m6864.check models[4]! input11 = true := by decide +kernel

def input12 : Chunk := ⟨0,
      wordBlock 18 60 0x4ec89611a58c6967206148d8b2062c89cb1a74469d122941d2547497122604c999326a489a93a8295a22468895a32428c91ab2a6e091b82a7044cc113b0648c1933084ec59d3304ccc1d0145e054ac285e0a2d442b510caca6a029ad4baa02eb894d08534ad670859e31895172c21d151869421a5e971425d51a1632aca0b863302e2c594330e2 ++
      wordBlock 18 4 0x2c2a4b8a934244dc91⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism0Modes.m2472.check models[4]! input12 = true := by decide +kernel

def input13 : Chunk := ⟨0,
      wordBlock 18 60 0x58c69671a60c8d852362489892362c8a5074951d25c7498132624898932624e999326a489a93a8295a12428491a12568891a22568c90a32470248c0933024ec1133044ec1923064cc2138145e054ac285e0a2d442b510caca6a029ad4baa02eb894d08534ad670859e31895172c21d151869421a5e971425d51a1632aca0b863302e2c594330e2 ++
      wordBlock 18 7 0xd09135a5531224ec893d204f48d611a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism0Modes.m1014.check models[4]! input13 = true := by decide +kernel

def input14 : Chunk := ⟨0,
      wordBlock 18 51 0x16950b48c4a4e2c2a4dc914c4893b204ec89611a58c69832260c8d8523941d25474981326648999328295a22468895c1133044ec2138145e054ac285e0a2d442b510caca6a029ad4baa02eb894d08534ad670859e31895172c21d151869421a5e971425d51a1632aca0b863302e2c594330e2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism0Modes.m528.check models[4]! input14 = true := by decide +kernel

def input15 : Chunk := ⟨0,
      wordBlock 18 60 0x35254d6954e48139224e48d3d2359c69892062489892362c899b1a7846a5c7498922624c9893a6a489a93a8490a12468495a32428c91ac2a6cca9c0923024cc093b0648c19332674d41d0145e054ac285e0a2d442b510caca6a029ad4baa02eb894d08534ad670859e31895172c21d151869421a5e971425d51a1632aca0b863302e2c594330e2 ++
      wordBlock 18 11 0x2ac99c59b316de0e2a4424c11138547418c68baa935240d491⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism0Modes.m852.check models[4]! input15 = true := by decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 18 60 0x3724531224ec893d204f48d611a58c6983236148d8b2062c899b1a7846a5074951d2604c999326a489a93a8295a22468895a32428c91ac2a6cca9c1133044ec1923064cc213b2674d41d0145e054ac285e0a2d442b510caca6a029ad4baa02eb894d08534ad670859e31895172c21d151869421a5e971425d51a1632aca0b863302e2c594330e2 ++
      wordBlock 18 14 0x6a40267409c8029190b48c444e131204ca9151d0631a2c2a4d09135a40d695⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism0Modes.m366.check models[4]! input16 = true := by decide +kernel

def input17 : Chunk := ⟨0,
      wordBlock 18 31 0xa4de2ddb149b55b3656d035b4218151725a6136b84e565a46969425bb2a0632a5b4bb22300e2c4b6b366004a54131a091d025231213848a936a4137206048a6c48a0247004c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism0Modes.m798.check models[4]! input17 = true := by decide +kernel

def input18 : Chunk := ⟨0,
      wordBlock 18 32 0x2ddb148ce526d56cd95b40d6d0860545c96976c42136b84e565a46969425bb2a0632a5b4bb22300e2c4b6b366004a54131a091d025231213848a936a4137206048a6c48a0247004c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism0Modes.m312.check models[4]! input18 = true := by decide +kernel

def input19 : Chunk := ⟨0,
      wordBlock 18 32 0x2ddb148ce526d56cd95b40d6d0860545c96976c42136b84e565a46969425bb2a0632a5b4bb22300e2c4b6b366004a54131a091d025231213848a936a4137206048a6c48a0247004c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism0Modes.m150.check models[4]! input19 = true := by decide +kernel

def input20 : Chunk := ⟨0,
      wordBlock 18 60 0x62655cb4e74445d14c8687a1b5e86e8a5cd19758e5d9198d8e639598e8a841ea10ae848ca123a84cea168eac2bab68ee08cb868b022bc08d70262c098f02d5c0d8f1635c5b573062cc344ad6334344dcd14c6893ba252b398363615318563708adc235730ae179598532674ca0e5683a2a2656a635aa07aa835c133b08cec2347141ec50af1a1e ++
      wordBlock 18 36 0x7558ee395ce338baa83535939a559c61d102971c2634bb82073044052ac151e0a1d4291e109d442ab29d30bace2ed88bba235338d54c3558d38ce4e34539955334566cc59d31679562079891162455894e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism0Modes.m9244.check models[4]! input20 = true := by decide +kernel

def input21 : Chunk := ⟨0,
      wordBlock 18 55 0xd4ab4e47a62752eb38d4ce3558d38ce4e6554ace59e5585637453217959758e614c98d8e639598e8a674ca0e56841ea2656a635aa07aa835ab0aee1a2c08af0235c133b08cec2347141ec50af1635c687b30d12a344acd150e894ba270d8dcd63750addc2b85532174ca9e56a995b88d6e635c533b1acece07b3a1e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism0Modes.m4870.check models[4]! input21 = true := by decide +kernel

def input22 : Chunk := ⟨0,
      wordBlock 18 60 0x62445c23572879cb4e730add11174531e14c80e5603a285e561b5e86e8a2d638ee8a5d6397646614c98d8e639598e8a674ca0e5683a2a107a842ba1232848ea168e8995a507a942ba98d6a81eaa0d6ac2bab68eb1a2b30aee08cb868b022bc08d70262c098f02d5c133b08cec2347141ec50af1635c5b571a1ec98d73062cc347422bd08d750d1 ++
      wordBlock 18 5 0x138ce4e6554ace59e558835⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism0Modes.m2521.check models[4]! input22 = true := by decide +kernel

def input23 : Chunk := ⟨0,
      wordBlock 18 60 0xb8232e102b868ae1acb8876e285b9876e685c0877022bc08d70262c098f0265c0bcb034bc0d8f04cec135b08cec234708d6c50af142ec535b162cc591316d5c687b1a2ec6b5b261dc98d7302ccc10b3062cc20730d1cc3cb3102ce0bb3846ce8bb3a46d08af4233d08d742f2d411350d1d43c8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 60 0x7856615ac868ba1ad686d7a1ba28b5662d638ee8a5446970ce5c73972065cd19752e5d599758e5d9198566621d9890a624398916628598e5663a298e96664499d328395a0e968433a122e848ca123a84cea135a85a3a16b28995a2696941ea50ba95aca9876a635a9e96a81daa07aa9a5ab066ac81ab68eb081ac68ab1acb30aecc33b8066e084 ++
      wordBlock 18 17 0x167056245989a56a565c34b728c9cb027352dd11174531d159750cdd503770cddd0378409e14c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism0Modes.m9082.check models[4]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨1,
      wordBlock 18 60 0xb832ae11ab8652e1a2b8a36e688b9a37022bc08d70262c098f02cdc0b570313c0d8f0466c133b0866c233b08d1c507b1635c59831670c59d316a8c5b4316d4c5b571710c5c631a1ec98d72660c99c32674cc0a73062cc1d330a9cc32b30d1cc5873866ce9833a66d08af4235d0b2b5074d434415130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 60 0x86aa21b5886d7a1ba286ea22c708b5862d638e9823a668ee8a5074946525474973465d63976425d919764e614c98a3662ca98d2a635a98d8e639598e8a674ca107a842ba119a848ca123a84cea164e85a3a22368995a507a942ba5652a635aa0d6ac2bab1c2aca8ab2a6ad18ab682ada1ab68eb0a9ac68acc2bb3222cca8b32a6e01ab8232e0a9 ++
      wordBlock 18 20 0x6a0d5c22b72879cb1872c69cb4872d29cb4e730add034741d1d16174651d51377441dd1378469e14c80e8a1a70⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism0Modes.m9082.check models[4]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 18 60 0x5230148e0a44429151098842632b344bb5e352ad391e52e894da359bd5c36372d89cd63750addc2b85532174c86d3a5dab989d6a795aa656ad91b88d6e635c533b16ccc6b3b381ece878a74c2eb38d4ce35530d5634e33938d14e6554cd159e55881e620d5ca1e745321ba29758e636398e5663a2a107a842bab0aee1a2c08af0235c58d730d1 ++
      wordBlock 18 10 0x62446039585e568395a1232e08cc098b04cec233b3062⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism0Modes.m4708.check models[4]! input25 = true := by decide +kernel

def input26 : Chunk := ⟨0,
      wordBlock 18 60 0xac68ab1acb30cee019b8076e01eb8112e085b8232e102b8876e285b9876e685c098b0263c099702d5c0b5b0363c135b08d1c235b142bc50bb14d6c58b3162ec5b4716d5c5b5b1a2ec6b5b2635cc0af302ccc0bb3046cc18b3081cc40b382ece11b3a2ece91b4233d08d742f2d411350d1d43c8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 60 0x7740de10278531e15980e9615ac85e5617ac86b5a1b5986eb22d598b58e3a468ee8a5044951125446970ce5c44971ce5c81973465d919765660449853261599890a62439891262459891a628598d32664499d3283a2a0e96848ba1232848ea135a85a3a169689a5a50ae942ea56b2a635a9e96a81eaa0d6a9a5ab066ac35ab68aada3ab696b081 ++
      wordBlock 18 18 0x59b39671d59d3189a56a0d5a95970d2dca3372d2dcb4c72d39cd4b740d5d08174445d4337540ddc33⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism0Modes.m7624.check models[4]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 18 60 0xb32a2cca9b806ae01eb8232e08db832ae11ab8a36e688b9a370260c098b0266c0a3702cec0b570313c0d8f0466c133b0866c233b08d1c507b142bc587b16a8c5b4316d1c5b5316d5c5c631a1ec98d72670c99d33029cc0af3062cc19b30a9cc5873866ce9833a66d08af4235d0b2b5074d434415130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 60 0x77441dd1378469e14c80e5617958687a1aa886d621b5a86d7a1b9486ea22c708b5862d638e9823a668ee8a5194951d25594971d25cd1976425d919764e5d9497656614c98a3662ca98d32635a99d328488a1232848da123a84cea144e85a3a22368995a507a942ba5652a635aa07aa835ab0d6ac70ab462ada0ab686ada2ab68eb0a9ac68acc2b ++
      wordBlock 18 7 0x166ce728adcb4e730add07474651d513⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism0Modes.m7624.check models[4]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 18 60 0xb8a16e61db9a17022bc08cf0235c098b0263c099702cec0b5702d6c0bcb04cec135b08cec234708d6c50af142ec535b162cc58bb1644c5b4716d5c5b5b1a1ec68bb1ad6c98772635cc0af302ccc0bb3042cc11b3062cc34730f2ce0bb3846ce8bb3a46d08af4233d08d742f2d411350d1d43c8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 60 0x9758e5d919765660449853261599890a62439891262459891a639598e8a63a599912674ca0e5683a2a107a842ea10ce848ba1232848ea165685a3a169685aca265689a5a507a942ba50ba95aca98d6a7a5aa07aa835aa696ac19ab076ac35ab206ada2ab68eada5ac206b1a2ac6b2cc2bb30cee019b8076e01eb8212e085b8232e1a2b86b2e21d ++
      wordBlock 18 18 0x6258da8356a565cb4e7352dd14c7740de159856b2179586e8a1bac8e91a3ba2941125446971125d4b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism0Modes.m3250.check models[4]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 18 60 0xb82a6e194b868ae28db9a22e68dc08af0235c09830262c098f0266c0b3702cec0b570466c133b0866c233b08d1c507b142bc587b1635c59831670c59d316d0c5b4716d4c5b571a1ec98d72660c99c32674cc0a7302bcc18b3066cc1d330cacc3473866ce9833a66d08af4235d0b2b5074d434415130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 55 0x1d5137744e1ba286ea22d618b58e3a608e99a3ba2941d25474956525c749758e5d919764e5d9497656614c98d2a635a98d8e639598e8a674ca0a3683a2a168e888da2656941ea50ae9594a98d6a81eaa0d6ac2bab0d6ac88ab2a2aca9ab682ada1ab68aada3ac2a6b1a2b30aecc88b32a2cca9b806ae01eb8232e08d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism0Modes.m3250.check models[4]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism0Modes.m3246,[input0]⟩,⟨prism0Modes.m1788,[input1]⟩,⟨prism0Modes.m1626,[input2]⟩,⟨prism0Modes.m9024,[input3]⟩,⟨prism0Modes.m7566,[input4]⟩,⟨prism0Modes.m3192,[input5]⟩,⟨prism0Modes.m2706,[input6]⟩,⟨prism0Modes.m7404,[input7]⟩,⟨prism0Modes.m1572,[input8]⟩,⟨prism0Modes.m1086,[input9]⟩,⟨prism0Modes.m7350,[input10]⟩,⟨prism0Modes.m6864,[input11]⟩,⟨prism0Modes.m2472,[input12]⟩,⟨prism0Modes.m1014,[input13]⟩,⟨prism0Modes.m528,[input14]⟩,⟨prism0Modes.m852,[input15]⟩,⟨prism0Modes.m366,[input16]⟩,⟨prism0Modes.m798,[input17]⟩,⟨prism0Modes.m312,[input18]⟩,⟨prism0Modes.m150,[input19]⟩,⟨prism0Modes.m9244,[input20]⟩,⟨prism0Modes.m4870,[input21]⟩,⟨prism0Modes.m2521,[input22]⟩,⟨prism0Modes.m9082,[input23]⟩,⟨prism0Modes.m9082,[input24]⟩,⟨prism0Modes.m4708,[input25]⟩,⟨prism0Modes.m7624,[input26]⟩,⟨prism0Modes.m7624,[input27]⟩,⟨prism0Modes.m3250,[input28]⟩,⟨prism0Modes.m3250,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[4]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span3246 : prism0Modes.m3246.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span1788 : prism0Modes.m1788.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span1626 : prism0Modes.m1626.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span9024 : prism0Modes.m9024.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span7566 : prism0Modes.m7566.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span3192 : prism0Modes.m3192.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span2706 : prism0Modes.m2706.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span7404 : prism0Modes.m7404.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span1572 : prism0Modes.m1572.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span1086 : prism0Modes.m1086.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span7350 : prism0Modes.m7350.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span6864 : prism0Modes.m6864.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span2472 : prism0Modes.m2472.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span1014 : prism0Modes.m1014.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span528 : prism0Modes.m528.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span852 : prism0Modes.m852.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span366 : prism0Modes.m366.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span798 : prism0Modes.m798.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span312 : prism0Modes.m312.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span150 : prism0Modes.m150.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span9244 : prism0Modes.m9244.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span4870 : prism0Modes.m4870.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span2521 : prism0Modes.m2521.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span9082 : prism0Modes.m9082.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input23 verified23).append (ModeRow.Span.leaf input24 verified24))

theorem span4708 : prism0Modes.m4708.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span7624 : prism0Modes.m7624.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span3250 : prism0Modes.m3250.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.prism0Rows2
