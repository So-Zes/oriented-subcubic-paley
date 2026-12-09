module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix01112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix01121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows2

def input0 : Chunk := ⟨0,
      wordBlock 24 22 0x976b9d989ceeab658dc5b2e610946e2ab6f12d5b5c3526b135a4a84e4d2a4f491851edaa5a36f162c913740816875b5c94edaa989a5ca3248db8040dc19266cc0226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m14364.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 45 0x622a707051617061547061a5729194729a707461947461a576082e7628a886baf1872c9d875d5c948c9d94e39d97239d98821d9a9a709abaf1a11470a11d18a32c9da34c98a34d18a8318aa86194ab40caab418ab830d6b90433b910e6b91470c0c318c1a668c1a6a8c430d6c430e6c43161c450e1c5a161c5a6a8cc5154cc8153cc821dccc318⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m204228.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 43 0x2d042635a42535a6814f480b4f580b51ed44535d445996445a08336228b16298b0729a4474688d7608337628b186bc8186bd41872c81875d4494822e94e394972c8198822e9a9a449ab216a1145ca32458a32c81a34458a34d02ab4d02b83466b9041db91426b9145cb91466c0c32ac19644c1a328c5a681cc5313cc8313ccc32a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m204228.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 42 0xccc813cd82262ec57351966e5998ee6228a862cb33705194729194729a707461a576082e7628a886baf1872c9d875d5c94ec9d972c9d98821d9a9a709abaf1a11470a11d18a34c98a8318aa86194ab418aab4d18b830e6b900e6b910e6b91470c0c318c0c6a8c1a668c450e1c45161c5a161c5a6a8cc8153cc821dccc318⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m29268.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 42 0x638f108e3aa1155612d042635042651964451ed44535d445996445a38f16228b1629a4462c8b062cb0274688d76083376288d86bac286bd41872d41875c8194822e94e394972c8198822e9a92169a9a449ab216a1145ca34458ab4d02b9145cc0c313c19328c19644c1a328c1a681c5a681cc5213cc5313cc8313ccc32a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m29268.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 15 0x7298d6ab454bc5a3a506246806346e08c89808e89d1113301153332ab6b151ed2a62c813875a5ca3240dc1a225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m8127.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01121.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 39 0xc88d616054b1903a506240d0a342e1112262d56b12d5a5c2ec6702ec6b035a468599ca8599d285a36b15a3d2a7058137298167298d694ea5c94ed2a972a58972b189a9330a8640dab454bc4322606246806346e08c89808e89d1113301153332ab6b151ed2a62c813872a58a3240dc19226c1a225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m185274.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 46 0x2d5af15a37aa76217194ed5ca86ca5b9119cc45654ccc0ea2936b135054b36054b4c88d64e08d6526d2a84da5c9883a59903a50552332d56b12d5a5c2ec6704f4898599ca85a36b15a3d2a7058137298d694ea5c94ed2a972b189a9330a8640dab454bc43226c5a3a506246808c8981113302ac6b0519d2862981662c813875a5ca3240dc19226c1a225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m67176.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 40 0x5997849ab382cc50e1cc80d62d56b12d5a5c2ec6702ec6b035a4684f4898519ca8599d285a36b15a3d2a7058137298d6872b1894ea5c94ed2aa8640dab454bc43226c5a3a506246806346e08c89808e89d1113301153332ab6b12ac6b0519d2851ed2a62c813872a58875a5ca3240da3440bc19226c1a225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m27810.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 24 0x72d813ab640dc5b22605289d06346e08e89d0a433310946e1153332ab6b12ac6b03526b14e4d2a519d2851ed2a629816740816872a58875a5c989a5ca3440bb8040dc1a225cc0226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m14688.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 40 0x2936b1526d2a76054b84da5cb903a5cc88d605523306233006240d08c46808c8130a342e10e81d1112261118982d56b12ec670599ca85a3d2a7058137298d694ea5c94ed2a972b18a8640dab454bc43226c5a3a506246806346e08c8981113302ab6b12ac6b0519d2862c813872a58875a5ca3240dc1a225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m10314.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 19 0x903a509133009533312054b1224684e2d285226705a267076c81384cca89b4a58bb540b0518980a233010c4683556b174581398ea5ccc3226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m39717.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01112.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 39 0x72c95372ca58975b9cab258dab2d28b3454bc592e6c596b0c9a3a50488d604e89d0903a509133009533312054b122468291b182d1b182d942e5226705a267076981676b81676c81384cca894cca89ac233bb240dbb540bcd9226cde2250518980a233010c4683556b14e3d2a98ea5cb8640dcc3226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m216864.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 36 0x355b9c4e377172c953975b9c98eceaa2046eab258dc592e60488d604c8980888d60903a509133009533312054b122468291b182d942e35942e3696b036b6b14f281d76b8169ac2339b4a58cda225cde2250518980a233010c4683556b14e3d2a74581398ea5cb8640dcc3226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m98766.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 43 0x4e082e51e7aa535d5c5998ee5a38ee6228a8622a70629b3062ca707051947061547061a5729194729a707461a576082e76218d7628a8872c9d875d5c94821d948c9d97221d98821d9a9a709abaf1a11470a32c9da32d18a830d6a860caa86194ab40caab418aab4d18b91470c0c318c0c668c1a6a8c450e1c5a0e1c5a6a8cc821d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m203742.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 45 0x2d042635a4254e08334f4d024f580b519d4451e7845356445996445a08335a38f16228b16298b062c8b062cb0274680d76088d76280d7628b186bc8194822e94e394972c819a92169a9a449ab216a1145ca32458a32c81a34458b83466b9041db91426b9145cb91466c0c32ac19328c19644c1a328c1a681cc5213cc5313cc822ecc8313ccc32a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m203742.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 39 0x72c953975b9cab258dc592e60488d604c89804e89d05089d06054b0888d60903a50913300953330a033310846e12054b12246812346e3696b04dad284f281d52267076c81384cca894cca89ac2339b4a58bb240dcd9226cde2250518980a233010c4683556b14e3d2a74581398ea5cb8640dcc3226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m46278.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 37 0x2eb77159ecea72c95372ca58975b9cab258dab2d28c592e6c596b004e89d06054b0888d60903a50953331103a512054b291b182d942e4e2d284f281d52267076981684cca896c2339ac233bb540bcd9226cde2250518980a233010c4683556b14e3d2a74581398ea5cb8640dcc3226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m41904.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 43 0x11539c2ecb334f4d1851e7aa535d5c5998ee5a082e5a366e6228a8629b3062ca70705194729a707461a576082e7628a886baf1875d5c948c9d94e39d94ec9d97221d972c9d98821d9a9a70a11d18a34c98a8318aa86194ab40caab4d18b830d6b90433b91470c196a8c1a668c1a6a8c43161c450e1c45154cc821dccc153ccc318⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m28782.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 47 0xc438d6cc8713cde2250a38f110e3aa1155612d556135042635e4254f580b51e784535d445996445a08336228b16298b062c8b062cb0274680d74688d76080d76280d7628b186bac286bc81875c81875d4494822e94e3aa972c8198822e9a92169ab2169abac2a32458ab4d02b83426b9041db90466b9145cc19328c19644c1a328c5a681cc5313ccc213ccc32a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m28782.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 41 0x4e082e5998ee6228a8629b3062ca707061547061a5729a707461a576018d7628a886baf1872c9d875d5c94839d94e21d98821d9a9a709abaf1a11470a11d18a32d18a8318aa86194ab40caab4d18b90433b910e6b91470c0c318c0c6a8c1a6a8c430e6c43161c45154c5a0e1c5a6a8cc8153cc821dccc153ccc318⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m197910.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 44 0x8e32a08e3aa0a38f110e3aa11545c2d04262d556135a4254f480b51978451e64451ed445356445996445a08335a38f16298b062c8b062cb0274680d76083376088d86bd41875ac194822e94e3aa972c819a92169a9a449abac2a32458a32c81ab4d02b83426b83466b91466c19328c1a328c1a681cc5313cc822eccc213ccc313ccc32a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m197910.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 46 0x622a70629a7062ca707061547061a5729194729a7076082e76218d7628a886baf1875d5c94ec9d97239d972c9d98821d9a9a709abaf1a11d18a32d18a34c98a34d18a830d6a8318aa860caa861a5ab40caab418aab4d18b830d6b90433b910e6b91470c0c668c0c6a8c196a8c1a6a8c43161c450e1c5a161c5a6a8cc5154cc5161cc8153cc821dccc318⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m79812.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 46 0x628b108c32a08e3aa10e3aa11146611545c1155612d556135042635a4254e08334f480b51978451ed44535784535d445996445a08335a38f16228b1629a4462c8b062cb02729a4474680d76083376088d86bc8194821694e3aa972c819a9216a1145ca32458a34d02ab4d02b83426b91466c0c313c19328c19644c1a681cc5213cc5313cc8216ccc32a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m79812.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 41 0x72c953975a5c975b9ca1046eab258dab2d28c08333c592e6c596b00488d604c89806054b0888d60903a50913300953331103a512054b12346e35942e3696b04ded2a4e2d285226705a26705b281d84cca89ac2339b2a589b4a58bb240dcda2250518980a233010c4683556b14e3d2a74581398ea5cb8640dcc3226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m40446.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 46 0x4e082e51e7aa5998ee5a382e5a38ee6228a8622a7062ca7062cb33705194706154729194729a7074619476082e7628a886baf1872c9d875d5c94821d94839d97221d97239d972c9d98821d9a9a709abaf1a11c98a11d18a32d18a830d6a830e6a8318aab418aab4d18b830e6b90433b91470c0c668c0c6a8c196a8c5a0e1c5a6a8cc5161cc821dccc318⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m184788.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 44 0x2abac22d55612ecb0235a4254e08334f4d024f580b51e78451ed445996445a08335a38f16228b16298b062cb0274688d76083376280d7628b1872c81875d4494822e94e39494e3aa972c819882169a9a449ab216a1145ca34458b83426b83466b9041db90466b91466c0c313c19644c1a328c1a681cc5313cc822ecc8313ccc213ccc32a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m184788.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 45 0x3504334f4d1859982e5998ee5a382e5a38ee622a7062cb33706154729194729a707461a576082e76218d7628a886baf1875d5c94839d948c9d97221d97239d972c9d98821d9a9a709abaf1a11470a11c98a11d18a32c9da32d18a8318aa86194ab418ab830d6b90433b91470c0c6a8c196a8c1a668c450e1c5a161c5a6a8cc8153cc821dccc318⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m66690.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 24 45 0x555610a38f110e3aa1114662d555c35042635e4254e08334f480b519d4451e784535644535d445a38f16228b162c8b062cb02729a4474688d76080d76280d7628b186bac286bd41875c8194e39494e3aa972c819882169a92169a9a44a32458ab4d02b83426b83466b90466b91426b9145cc0c32ac19644c1a328c5a681cc5213cc5313ccc32a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m66690.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 45 0x4f4d1859982e5a38ee622a70629a70729a7074619476082e76218d7628a886baf1875d5c94821d94e39d97239d98821d9a9a709abaf1a11470a11c98a32c9da32d18a34c98a830d6a8318aa860caa861a5b90433b910e6b91470c0c318c0c6a8c1966ec196a8c1a668c1a6a8c430d6c450e1c45161c5a0e1c5a6a8cc5154cc8153ccc153ccc318⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m27324.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m14364,[input0]⟩,⟨cubeModes.m204228,[input1]⟩,⟨cubeModes.m204228,[input2]⟩,⟨cubeModes.m29268,[input3]⟩,⟨cubeModes.m29268,[input4]⟩,⟨cubeModes.m8127,[input5]⟩,⟨cubeModes.m185274,[input6]⟩,⟨cubeModes.m67176,[input7]⟩,⟨cubeModes.m27810,[input8]⟩,⟨cubeModes.m14688,[input9]⟩,⟨cubeModes.m10314,[input10]⟩,⟨cubeModes.m39717,[input11]⟩,⟨cubeModes.m216864,[input12]⟩,⟨cubeModes.m98766,[input13]⟩,⟨cubeModes.m203742,[input14]⟩,⟨cubeModes.m203742,[input15]⟩,⟨cubeModes.m46278,[input16]⟩,⟨cubeModes.m41904,[input17]⟩,⟨cubeModes.m28782,[input18]⟩,⟨cubeModes.m28782,[input19]⟩,⟨cubeModes.m197910,[input20]⟩,⟨cubeModes.m197910,[input21]⟩,⟨cubeModes.m79812,[input22]⟩,⟨cubeModes.m79812,[input23]⟩,⟨cubeModes.m40446,[input24]⟩,⟨cubeModes.m184788,[input25]⟩,⟨cubeModes.m184788,[input26]⟩,⟨cubeModes.m66690,[input27]⟩,⟨cubeModes.m66690,[input28]⟩,⟨cubeModes.m27324,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span14364 : cubeModes.m14364.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span204228 : cubeModes.m204228.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span29268 : cubeModes.m29268.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span8127 : cubeModes.m8127.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span185274 : cubeModes.m185274.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span67176 : cubeModes.m67176.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span27810 : cubeModes.m27810.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span14688 : cubeModes.m14688.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span10314 : cubeModes.m10314.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span39717 : cubeModes.m39717.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span216864 : cubeModes.m216864.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span98766 : cubeModes.m98766.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span203742 : cubeModes.m203742.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span46278 : cubeModes.m46278.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span41904 : cubeModes.m41904.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span28782 : cubeModes.m28782.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span197910 : cubeModes.m197910.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span79812 : cubeModes.m79812.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span40446 : cubeModes.m40446.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span184788 : cubeModes.m184788.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span66690 : cubeModes.m66690.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span27324 : cubeModes.m27324.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows2
