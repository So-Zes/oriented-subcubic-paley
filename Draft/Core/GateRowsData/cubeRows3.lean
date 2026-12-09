module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix02111
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix0222
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows3

def input0 : Chunk := ⟨1,
      wordBlock 24 43 0xa38f110e3aa11545c2d042635042635a4254e08334f480b51e78451ed445996446228b162c8b062cb0274688d76083376088d76280d7628b186bc8186bd41872d41875ac1875c8194822e972c8198822ea11466a32458a34d02b83466b9041db90466b91426c0c32ac19328c19644c1a681c5a681cc5213cc5313cc8216ccc32a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m27324.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 45 0x59bd2a72d85472d95472d99486d2f186d333976225976a5c976b9d989b18989ca8a12468ab64caab658dc5b226c5b2a1c5b361cc0233cc033304a89d04b8d608b8d60943331163a512146e12554b2d4b182d842e36a6b14dcd2a5216705b081d76881684aca89682339b1a5c05289d0a433310946e3526b14e4d2a740816989a5cb8040dcc0226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m14202.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 41 0x988b9db8358acc52e106240d08e81d0a342e1112261118981152332d56b12d5a5c2ec67035a4684f4898519ca8599ca85a36b15a3d2a6298d67058137298d6872b1894ea5c94ed2aab454bc1a3a5c43226c5a225c5a3a506346e08c89808e89d1113301153332ab6b1519d2851ed2a62c813875a5cc19226c1a225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m8370.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 24 0x72c953ab258dc592e60518980624a808c9180a233010c4681112662ab6f12d5b5c3556b135a4a84e3d2a51edaa5a36f162c913745813875b5c9a9270a3248db8640dc19266cc3226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m39960.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 35 0x706954948c2e94ea9d972a1d972b9d988c6e988ceea834caa8358aa864caa8658dab44caab458ac1a2a5c432e6c43361c452a1c452e1c5a2e1cc536106248d0624a808c9181112662ab6f12d5b5c35a4a84f491851edaa5a36f162c913875b5c94edaa9a9270a3248d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m26838.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 51 0x6289d08c3330a38d611146e11554b2d042e2d054b2ec54b35040d35e40d4e08164f48134f4d2a4f58135196705998165998d65a081d5a08d6622b18629a5c629b1862cb18705a5c706a5c74689d76081d76089d872ca89483a5972225972ca89882269a92269a9a5c9ab226a11ca8a11d28a32ca8a32d28a83d2aa86d2aab4d2ab9046ec0c670c0c6b0c19670c456b1c5a6b1cc5233cc8333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m197748.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 53 0x9abd2aa34333c1a89d2d042e2d054b2ec54b2ecb1835040d35a40d35e40d4f48134f4d2a5196705998d65a081d5a08d662289d622b18629898629b18705a5c74681d74689d76081676281d9482339722259723a5972ca89882269882339a92269a9a5ca1146ea11ca8a32468a34ca8a86d2ab8342eb9042ec0c333c0c670c19330c196b0c1a330c1a670c436b1c456b1cc5233cc5333cc8226cc8233ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m22788.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 26 0xc456b1c5a3a5cc53330623a508c54b1118d62ab42e2ac4682ec46835054b35ab184e08d64f467051e81d51e89d5998988752339723309883a506346e2ac6b051ed2a62c813875a5ca3440bc1a225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m178794.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 29 0x623a506322608c54b08e40d0a322610e40d1118d629ea5c2ec46835054b35ab1835ea5c4e08d64f46704f56b151e89d5356b1729b1886bd2a8752339723309883a59a9ca89abd2aa1142eab4ca8c5a67062c813a3440b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m60696.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 29 0x623a508c54b1118d62ab42e2ac46835054b35ab1835ea5c4e08d651989851e81d5356b162281d8723308752338753339723309883a59a9ca89abd2a06346e08e89d1153332ac6b051ed2a62c813872a58a3440bc1a225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m21330.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 30 0x10e40d1118d62ab42e2ac46835054b35ab184f46704f56b151e89d599898729b188752339723309883a59a9ca89a9d289abd2aa1142eab4ca806246806346e08e89d1113302ac6b0519d2862981662c813875a5ca3240dc19226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m8208.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 50 0x6289d08c3330a38d610e3a511146e11554b2acb182d554b2ec54b35a6b135e40d4f4d2a4f58135196705996705998d65a08d662289d622b18629898705a5c706a5c74689d76089d76289d9482339483a59722259723a59882269a9226a1146ea32ca8a34468a86d2aab4d2ab8346eb9046eb9146ec0c333c0c6b0c19330c1a330c436b1cc5233cc5333cc8226cc8233cc8333ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m197262.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 21 0x2d9b185b267062089d96cca8a1046ec083330518980a233010c468745813b8640dcc32260518d60a23a510c54b29ab182eb42e53467059e81d869ca8975233⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m39798.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 49 0x2d554b2ec54b4e08164f48135196705998d65a081d5a38d662289d622b18629898629b1862c89862cb18705a5c729a5c74681d74689d76089d872ca89482339483a594e2259722259723a59882269a92269a9a5ca1146ea11ca8a11d28a32468a32ca8a34468a86d2aab4d2ab8342eb8346eb9046ec0c333c0c670c19330c19670c1a330c1a6b1c436b1cc5233cc5333cc8333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m20844.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 30 0x4e3d7153465853478a59e8ea62088d620a6e745813869cb0869d5497539c98ea5498eaeaa10466a10d33b86425c08313c0869dcc32260518980518e60a23300a238d10c46810c5532eb41659e8257458a197520bb86454cc330a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m223128.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 28 0x29a7a529aae129ab2835543353465853478a534d4b62088d745813869ad6869cb0869d5498e21d98ea54a10466a10d33b86425c08313cc32260518980a23300a238d10c46810c5532eb4167458a1b86454cc330a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m48168.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 19 0x9a9ad6b90433b90466b91426b91470c0c658c19666c5a6a5cc821dcc8313ccc3180a338a10e5542ec4135998e67468a597220d97238dcc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m27027.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 39 0x622a68622b2862cb13729a5676088d86bd71872c8d875d4b94821694839d94e21d94e39497239d988a6e988aee9a92169a9a569ab216a11cb0a11d30a32c8da83d0ab83466b90433b90466b91470c0c313c19666c436a1cc5213cc8216cc821dccc3180558e10a330a10e5545998265998e67468a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m204174.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 39 0x705a5474688d76088d76280d7628a886bad686bcb186bd71872c8d875d4b94821d94839d97239d988aee9a92169a9a56a11cb0a32c8da34d0ba83d0aa86d0ab83466b90426b90433b91470c0c313c19666c5a6a5cc5313cc821dcc83130558e10a338a10e5542ec413599826746825b83416cc520b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m86076.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 23 0x53465853478a62088d74580b869cb0869d5497539c98eaeaa10466a10d33b86425c0869dcc32160518e60a23300a238d10c46810c5532eb41659e8257458a1b86454cc330a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m46710.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 27 0x53679d59b82e59b8ee624a68624b2a72da5486dcb186dd7397639da12cb1a12d30c0965cc09698c5b6a105289d0528e10a43330a438a10946e1095542ed41359b8267408a597620d97638db80456cc030b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m191052.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 24 0x59b8ee624a68624b2a72da5474088d86dcb197639d989a6ea12cb1a12d30ab6d0ac0965cc5b6a105289d0528e10a43330a438a1095542ed41359b8267408a597620db80456cc030b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m33588.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 41 0x6228a8706a5474688d76088d7628a886bd71875d4b94821d97239d988aee9a9a569ab216a11466a11470a11d30a32c8da86d0ab83426b90433b91466b91470c0c318c0c658c19666c5a6a5cc5213cc821dcc8313ccc313ccc3180558a10a330a10e5542ec4135998267468a597220db83416b83456cc520bcc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m29214.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 24 0x624a68624b2a86dd5497639d976c8d989a6ea12470a12cb1c0965cc09698c5b6a105289d0528a50a43330a438a1094561095542ed41359b82659b8e67408a597620db80456cc030b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m16092.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 24 0x97238db83456cc530b29e6a52d5ae135057335a5614e08ee4f48c2535d0b5a078d62c81386ba5694ed5498839d9a9384a11426a3240da86c8dc0c213c4366606246808c898111330⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m185220.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 26 0x29e6a52d5ae135057335a56135e5444e08ee535d0b5a078d5a378a62280d629816705b1386ba5694ed5498839d9a9384a3240da86c8dc19226c4366606246806346e08c89808e89d111330115333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m67122.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 22 0x7468a597238db83456cc530b35a56135e5444e08ee4f48ca4f58c162981694ed5498839d9a93949ab382c0c213c1a22506246806346e08c89808e89d111330115333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m27756.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 17 0x59b82674082697620db80416b80456cc020d0524700a48a810931829b6a13525614e48ca4e48ea536d0a72db1386da5498939c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m14634.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 25 0x4e382e53465853478a62088d620a6e74580b869ad6869cb0869d5497539c98e21d98ea5498eaeaa10466a10d33b8640dcc32160518980518e60a238d10c5532eb4167458a1b86454cc330a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m46224.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 37 0x76082e76280d7628a886bad686bcb186bd7194839d94e21d94e39d98821d988aee9a92169a9a569a9ad69ab216a11cb0a32c8da86d0ab83466b90433b90466b91470c0c318c0c698c19666c1a6a5cc5313cc8216cc821dcc83130558a10558e10a330a0a338a2ec4132ec553746825⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m27270.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m27324,[input0]⟩,⟨cubeModes.m14202,[input1]⟩,⟨cubeModes.m8370,[input2]⟩,⟨cubeModes.m39960,[input3]⟩,⟨cubeModes.m26838,[input4]⟩,⟨cubeModes.m197748,[input5]⟩,⟨cubeModes.m22788,[input6]⟩,⟨cubeModes.m178794,[input7]⟩,⟨cubeModes.m60696,[input8]⟩,⟨cubeModes.m21330,[input9]⟩,⟨cubeModes.m8208,[input10]⟩,⟨cubeModes.m197262,[input11]⟩,⟨cubeModes.m39798,[input12]⟩,⟨cubeModes.m20844,[input13]⟩,⟨cubeModes.m223128,[input14]⟩,⟨cubeModes.m48168,[input15]⟩,⟨cubeModes.m27027,[input16]⟩,⟨cubeModes.m204174,[input17]⟩,⟨cubeModes.m86076,[input18]⟩,⟨cubeModes.m46710,[input19]⟩,⟨cubeModes.m191052,[input20]⟩,⟨cubeModes.m33588,[input21]⟩,⟨cubeModes.m29214,[input22]⟩,⟨cubeModes.m16092,[input23]⟩,⟨cubeModes.m185220,[input24]⟩,⟨cubeModes.m67122,[input25]⟩,⟨cubeModes.m27756,[input26]⟩,⟨cubeModes.m14634,[input27]⟩,⟨cubeModes.m46224,[input28]⟩,⟨cubeModes.m27270,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span27324 : cubeModes.m27324.Span models[7]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span14202 : cubeModes.m14202.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span8370 : cubeModes.m8370.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span39960 : cubeModes.m39960.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span26838 : cubeModes.m26838.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span197748 : cubeModes.m197748.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span22788 : cubeModes.m22788.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span178794 : cubeModes.m178794.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span60696 : cubeModes.m60696.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span21330 : cubeModes.m21330.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span8208 : cubeModes.m8208.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span197262 : cubeModes.m197262.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span39798 : cubeModes.m39798.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span20844 : cubeModes.m20844.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span223128 : cubeModes.m223128.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span48168 : cubeModes.m48168.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span27027 : cubeModes.m27027.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span204174 : cubeModes.m204174.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span86076 : cubeModes.m86076.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span46710 : cubeModes.m46710.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span191052 : cubeModes.m191052.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span33588 : cubeModes.m33588.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span29214 : cubeModes.m29214.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span16092 : cubeModes.m16092.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span185220 : cubeModes.m185220.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span67122 : cubeModes.m67122.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span27756 : cubeModes.m27756.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span14634 : cubeModes.m14634.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span46224 : cubeModes.m46224.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span27270 : cubeModes.m27270.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows3
