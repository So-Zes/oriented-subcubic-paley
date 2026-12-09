module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.prism0Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism0 elementary gate -/

namespace Seven.GateBits.prism0Rows4

def input0 : Chunk := ⟨0,
      wordBlock 18 31 0xe74c573459a1e6a079e14c80d8e2d6397646848ec098f2635cc188046301230048e0223809110245494ab25b549b5e4a3d5291e6c589bb62909d64dabb4646dd91d833366cc⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism0Modes.m424.check models[4]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 18 60 0x32b38e74c45e555cd15a339a81e70531e14c8b58e3ba294e56942bac68b10d1d08d750d10545028612ea08d4d3353cd39a64e6b94cf359c11894d62595ca3074411d11486eba5c4198d36635da165a85a6ab0c2e082b822b02cbc0b4f1628cc1073061052ac151e0a1d4291e109d442ab2ed89891162455cb4ea1232848eab68f0262c098f16d5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism0Modes.m6688.check models[4]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 53 0x14cd186e8a63a205450286110a28a75d2ea08d4d3353cd39ae533cd670462535ca2874411d11486eba5c4198d36635da169aac18b820ae08ac0b4f1618cc1073061052ac151e0a1d4291e109d442ab29bd4bb62536ad66cc62445891572d39d11186d7a5d91a1232848eab68ee08cc098b0263c5b573062⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism0Modes.m2314.check models[4]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 54 0x85e56942ba868aa635aa07b04cec234710d1c507b1a1ed08d428612ea08d4d3353cd39a64e6b94cf359c11ca30744525c4198d36635dab0c2e082c0b2f1628cc10414ab0547828750a478427510aaca6f52ed894dab59b31891162455894e72d39d11186d7a5d91a1232848eab68ee08cc098b0263c5b573062⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism0Modes.m370.check models[4]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 18 32 0x32b39179559b319a1e7444603958b58e3ba297646848ca123a941eac68acc2bb82330262c98d73062d08af4235d43440463024440915252ac955e49bd528f56c58a4275b764766cc⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism0Modes.m208.check models[4]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 34 0x547828750a47842ab29bd4bb62536ad66cc5a339891570531cb4e74445d83586d7a539597646848ca123aada3b907b0262c098f16d5cc18b322b04aac13150918c251e121d581112958e81a2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism0Modes.m154.check models[4]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 18 60 0xce999839560e8a51a2a233a88d1c153305630544c28662eaa167187440a5c70b8204145e0a2d4432b29ad4a74c35338d54c4e3453995533454d2b620d5ca0e8697a1ba298d8e63a2a133b02232b58cd0d13734531a24ee894ace60d8d854c6158dc22b730ae179598532674ca0e5683a2a2656a635aa07aa835c133b08cec2347141ec50af1a1e ++
      wordBlock 18 8 0x7744ea9a5b9a16e68dc535b3846ce19b3a46⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism0Modes.m9238.check models[4]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 18 60 0x7353288d1a9e8aa9a2b987b054cc53471ad10544c286610a34baa83535939a559c61d102971c2e08105178152b0a17828b510ad4432b29ad4bba2534ad674c62039881572d321a5e973468423c085702232b58cd0d13734531a24ee894ace60d8d854c6158dc22b730ae179598532674ca0e5683a2a2656a635aa0d704cec233b08d1c507b1a1e ++
      wordBlock 18 6 0xaa69714d6ce11b3a4660e89c34c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism0Modes.m7780.check models[4]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0xc5347382b0544c428d2eaa0d4d659c61d102971c2634ba1652e081c0b2b304429ad4a74c35530d5634e33938d1533454d2b59b39d0358697a1ba29758e5d9598e5663a2a103aac23ab68b022bc5857302b34344dcd14c6893ba252b398363615318563708adc235730ae614c99d328395a0e8aa635aa07aa835c133b08cec2347141ec50af1a1e ++
      wordBlock 18 12 0x7740ddd13b9a16e68dce91b3a6658689c34c856568235aa68ae21e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism0Modes.m3406.check models[4]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 18 60 0x59eb18563620b9895962695a95972839cb32730cdcd4b74205d14c7856617ac8697a1ad69511a5c819750e5d4b975665d7398e766644a0e56841ea56b2a635a9e96a9a5ab266b1acb30aee102b868ae21db8a17020bc0b8b02f2c133b166cc68bb261dc98d730e2cc40b3846d08d742f2d43c8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 5 0x338ee355cd38ee57345679d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism0Modes.m9076.check models[4]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 18 60 0x80e8a1aa886e6a1ba28b1822d638ee8a5c6097346614c98b2a639a99d32841ea119a84cea144e888da507a942ba98d6a835ab1c2ac98ab286ad18ac68acc2bb3222cca9b8652e1a2c08370215c0c4f0466c2347141ec59531668c59d316a8c5c632635cc1d330a9cc5873a66d08af4235d0b2815130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 12 0x6a0d5ca7072aa1cb2872cc1cc2b745d1d1947544ddd1378469e14c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism0Modes.m9076.check models[4]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 18 43 0xbaa83535939a559c625c7098d2c854c35344dcd14234539a24ee89854c6a0d5ca0e728adcb4c7853203a285e561a5e98532674ca0e8a840ea2656941eaa07aac35ab68ab1a2b807b0223c233b08d1c50af1615c587b16d1c687b2635d08d750d1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism0Modes.m1057.check models[4]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 60 0x708d5cb3272d31cc3374205d43378531e15985e5617ac8697a2d638ee8a5446970ce5cd1975065d5197656624498e768395a0e8a8416a108e8595a2656942ea56b2a7a5ab076b081ac68ab1acb30cee044b8216e285c082f04d6c233b08d1c98d7302ecc40b3846ce91b4233d08d742f2d43c8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 9 0xbb63534ad5d0358c0d66ce59e7583636258da959⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism0Modes.m7618.check models[4]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 18 60 0x7846a03a286aa22c708e99a3ba2941d25cd1976525d959853262ca98e36674ca109a8513a2656942ba98d6a835ab262ad18ac2a6b1a2b3222cca9b807ae08db8632e28db9a230215c0c4f0363c507b1615c59531668c5b471a1ec98d72660c99d33066cc3a73161ce19b3a60d08af42cad434415130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 8 0x622359b1a6a0d5cb30740d5d1547544ddd13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism0Modes.m7618.check models[4]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 60 0x8695a1b5986e8a2d59971125d419752e5d7397656624698e766644a0e8a840ea108e842ea2656941ea9876a635ab076ac35ab696b081ac6b2cc2bb868ae1acb8a17020bc08570223c133b08d1c50af161ec59b316d1c687b1ad6cc0bb30d1cc38b30f2ce0bb3846ce8bb422bd08cf42f2d43c8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 7 0x1cd4b770cddd0378566036385e5617ac⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism0Modes.m3244.check models[4]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 18 60 0x74585d51377441e11a80e8a1a7086e8a2c708b58e3ba2941d25c60971d25d9497656638d98e8a674ca109a848da2236942ba98d6a81eab0d6ac98ab286b1a2b3222cca9b807ae0a9b8652e1a2b9a230213c08d70266c59531658c59a31674c5b471a1ec99d330cacc3a73866d08af4235d434415130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 5 0x1cb1a72d31cc2b74469d14c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism0Modes.m3244.check models[4]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 18 53 0x1cd4ca9e8b1ad10a198428d2eaa139a559c62634b4ee895cd17853217958697a674ca0e8aa635aa0d6b1a2b30af08ced08d750d10a1d0ba85353c939ac59c0dd1109711a63592ed8cd4d14e689896372d31d03598d328595ab68ae01ec0b3b16d1cc0aca76353339894c728d61b95a168aac1ec0b47162b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism0Modes.m1786.check models[4]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 18 60 0x10a34baa87440a5c70b8207304421530a74c32b38d56339d3108d14e3393995533454d2b573456795620d59a1e72839d14c7853203a286e8a2d639758e636398e5663a2a103ab1a2b30af022bc08d72635d4344836341339a63579d32bba2d30af5cd134344dcd14c6893ba26158dc22b730ae614c99d328395a2656a635aa07b08cec507b1a1e ++
      wordBlock 18 5 0x1d54cb8e8b38d10544c2866⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism0Modes.m2758.check models[4]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 18 60 0xa198d4d64e695d10298d2ee081cc110152b0a17842b521530e74c423454d2b57345a83572839cb4c740d6039580e8a1a5e8ee8a5d95a507aac23ab68acc2bc585716d1c98d7422b20d8d04ce698d5e74c826569a1eaee8b5cd134344dcd14c6893ba2615318563708adc235730ae614c99d328395a0e8aa635aa0d704cec233b08d1c50af1a1e ++
      wordBlock 18 6 0xa22370466ce999c34caa68b14d1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism0Modes.m1300.check models[4]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 18 58 0x2ed8d4d2b72d321a5e97656ada2c5b4494d626aa127184a6952d186ec0a434b929c24c70d8110054c02338099526b4527a24a0d529a26c58db1a26e8ae423592d32d0d1b4656dcd1d833b621ed987b66ced9d30854c2158ccace39d3108ce42345099545e555cd166879a8357853203a28ee8a941ea50aeb1a2b30af2635d08af50d1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism0Modes.m7456.check models[4]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 32 0x72d32634cab68ab1a2c5b4750d12534496d126b4527a24a6892da26c0adb82b6e8ae434c92d324d4cb40d6d435b70d7601ed9878a76353339894c728d61b95a168aac1ec0b47162b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism0Modes.m1624.check models[4]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 18 60 0x72d321a5eab0d6ada2c587b16d1cc0ac088d253589aa849c6129a56c40a434b931c2d081b5652dc33b72076044d887494d126b4527a24a6892da26c0adb82b6e8ae434c93532d035b50d7601ed887b661ed9b3884ce21530856332b38e74c42345099545e555cd166879a81e78532036380e5603a28b58e3ba2a50aeb1a2b30af2635d08af50d1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism0Modes.m1138.check models[4]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 44 0xce11b3a46ce9998ba2a3347145e0544c286610a34d4d659c61d10298d2ee0810a17828b510ad4a6b534344dcd14c6893ba2534ad674c61531856362039c14c8697a5cd198532674ca0e5683a2a103a8995a868aac23c233b08d1c43471615c687b322b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism0Modes.m6835.check models[4]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 18 51 0xa6b52d58cdcd14ee894d2b5a339c14c85e561a5e94e56674ca2656a1a2b907b04cec4347322b2e918d446351d138854e2a5668559a35d0f286c421b1a9740e630398c6ae159cc6b283632ee894c2b97344142b0a0d442356233988d172b39d0d1a15328563ab58ee14cc0e5703a2c5e5731a2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism0Modes.m13396.check models[4]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 18 60 0x62655c23572c09cd4b74205d14c7540ddd0385e5617ac8695a1a5e9511a5c33972065d4398e56639d99912674c9a91a8395a0e968423a10ce85aca9e96a81eaa0d6ac99b868ae1acb8876e61dc082f02f2c133b04d6c233b08d6c50bb166cc6b5b30d1cc3cb3102cc8af382ece11b3a2ece918d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 7 0x138ee50bc94d2b5352d68ce6158d8959⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism0Modes.m9022.check models[4]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 18 60 0x72cc1cc2b741d1d14c74585d8357744e1a5086e6a1ba2973465d639853262ca99d3283a2a103a841ea109a842ba22368995a98d6a81eab1c2aca1ab2c2ad18b82a6e194b868ae28db9a370223c08af0313c219b08d1c50af1615c59631668c59d316a8c5c631a1ecc2a730e2cc3a7322bce99815130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 6 0x4ee894ace620d5c23572c29cb1a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism0Modes.m9022.check models[4]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 60 0x52bc94d2b58c0d67855a33983636158dc23372d2dd0337540e15ac85eb21a5e9511a5c449750e5d9598112624498d32639d9991283a2a0e96840ea108e8995a868aa7a5ab266e102b8876e41eb98770215c0b8b04cec234710d1c50af142ec535b162ec5b4716d6c6b5b302bcc2073102ce0b8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 6 0xcebb8a9592ed8cd5734e3b942f2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism0Modes.m7564.check models[4]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 18 60 0x745d1d5137744e17958697a1a6886e6a5474973465d5398532628d98b2a674ca0a368513a22368c88a868aa635aa07aa835ab0d6ac98ab286ada2b8236e0cab846ae18ab8632e41eb9a230215c088f0313c0d8f0466c19830866c4347142bc587b1654c59a31a1ecc19b30a9cc3a7322bce99815130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 9 0x1678d622358b1070531c23572c29cb30730add113⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism0Modes.m7564.check models[4]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 18 60 0x9750e5d4b975ce614c98d8e638298e76664499d328395a102e840ea108e85aca2696a1a2a9876a7a5aa0d6a9a5ab076ac35ab266e01db807ae1a2b86b2e61dc082f0215c08770223c08970233c0b5b04d6c234710d1c507b142bc587b166cc687b1ad6cc0bb30e2cc3cb322bce0bb3846ce918d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 10 0x7352dd4337740e179585eb21ba2875665044951125c44⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism0Modes.m3190.check models[4]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 18 60 0x72c69d14c74585d5137744e1a50869a25474971425c60971d25d9598532638d99d3283a2a12368995a3222a635aa07aa835ab0aeac35ab286aca9b82a6e18ab8652e19ab907ae688c08af0260c099b04cec19830866c2347142bc59531658c59a31674c687b3074cc38730e2cc3a7322bce99815130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 4 0x620398835708d5cb0a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism0Modes.m3190.check models[4]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism0Modes.m424,[input0]⟩,⟨prism0Modes.m6688,[input1]⟩,⟨prism0Modes.m2314,[input2]⟩,⟨prism0Modes.m370,[input3]⟩,⟨prism0Modes.m208,[input4]⟩,⟨prism0Modes.m154,[input5]⟩,⟨prism0Modes.m9238,[input6]⟩,⟨prism0Modes.m7780,[input7]⟩,⟨prism0Modes.m3406,[input8]⟩,⟨prism0Modes.m9076,[input9]⟩,⟨prism0Modes.m9076,[input10]⟩,⟨prism0Modes.m1057,[input11]⟩,⟨prism0Modes.m7618,[input12]⟩,⟨prism0Modes.m7618,[input13]⟩,⟨prism0Modes.m3244,[input14]⟩,⟨prism0Modes.m3244,[input15]⟩,⟨prism0Modes.m1786,[input16]⟩,⟨prism0Modes.m2758,[input17]⟩,⟨prism0Modes.m1300,[input18]⟩,⟨prism0Modes.m7456,[input19]⟩,⟨prism0Modes.m1624,[input20]⟩,⟨prism0Modes.m1138,[input21]⟩,⟨prism0Modes.m6835,[input22]⟩,⟨prism0Modes.m13396,[input23]⟩,⟨prism0Modes.m9022,[input24]⟩,⟨prism0Modes.m9022,[input25]⟩,⟨prism0Modes.m7564,[input26]⟩,⟨prism0Modes.m7564,[input27]⟩,⟨prism0Modes.m3190,[input28]⟩,⟨prism0Modes.m3190,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[4]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span424 : prism0Modes.m424.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span6688 : prism0Modes.m6688.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span2314 : prism0Modes.m2314.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span370 : prism0Modes.m370.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span208 : prism0Modes.m208.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span154 : prism0Modes.m154.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span9238 : prism0Modes.m9238.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span7780 : prism0Modes.m7780.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span3406 : prism0Modes.m3406.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span9076 : prism0Modes.m9076.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span1057 : prism0Modes.m1057.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span7618 : prism0Modes.m7618.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span3244 : prism0Modes.m3244.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span1786 : prism0Modes.m1786.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span2758 : prism0Modes.m2758.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span1300 : prism0Modes.m1300.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span7456 : prism0Modes.m7456.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span1624 : prism0Modes.m1624.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span1138 : prism0Modes.m1138.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span6835 : prism0Modes.m6835.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span13396 : prism0Modes.m13396.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span9022 : prism0Modes.m9022.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span7564 : prism0Modes.m7564.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span3190 : prism0Modes.m3190.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.prism0Rows4
