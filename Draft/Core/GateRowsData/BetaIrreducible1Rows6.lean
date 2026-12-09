module

public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible1Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible1Rows6

def input0 : Chunk := ⟨3,
      wordBlock 18 60 0x8b68a4274936b29046a52a69c74b040ecdac04b58135c056b4195b0664822f608e9024f10956425a50a56c42f61152445ad1232848f21252c49aa8487a122e84aa212d68a86e2af18b0764236928ce4a89932b6911ba81daa11ba9182a518b03dac47092eb0296310eb21a2bab46a4288928ae4cf2a5442ccf20534429a286aa62cf2a5346cc74 ++
      wordBlock 18 60 0x9222126087592c08d93650191b121c2139486e5222748aa062b638ae92901da40ae9c44a76b6a01eb02b6c1ad0658c22ce10e5045958b32ac4d104d9013a40644022600a460448886d722a898ab262b6192d2e4cd2a71929daca8076a035a9326ada5b00aec033b344acdaa066a8235c87076221e932369113a8198291a109d21b5986eb22288 ++
      wordBlock 18 1 0x24b94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible1Modes.m1188.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨7,
      wordBlock 18 60 0xd1b2b46f2d1c499195666a9c08da444ea066b13c71113c858f235cd02359b5968215a91aa411a94a9ab0d6cdacc9bcb4103d09d191ad666499b946a1c1c87072221c9aa72a26911ba5462a460a93c6a518ab192c0f6b11c2c4c9b332b12a8c4c431712c8d932761d02b742a8729d2ad1ac5aa59aa96a689cbaca5346acf2b31d31759c9c6b434c ++
      wordBlock 18 48 0x6658ec595c8b3998706644d995b66c6dc8337252ea01ea9076c48db1462c5adb32b7102bc4b5b2266c8aa322f6c99db4035d0bd9ca4472e52accaab40b1681c5d859a6466e91a0356aa25ab596ad85c992a40ba9c64a76529daca9326ada5b334acd12c4d93201dc9a272749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible1Modes.m1188.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨8,
      wordBlock 18 60 0x86eb222888b68a427492d33161ec821726f2d040f427404b58135c04e5013ac056b423a4093c425590958425a50a56c45ad1232848f21252c49aa8487a12a8870b622f68b0764236928ce4a8992b27111bc456f12a8c4c431712c9d8740add1a264bac0556428f210eb21a2b86b464c35c5aa7171a928ae4cf2d0a2014d10a68a1aa9c9c6b434c ++
      wordBlock 18 48 0x92e524d94c9b2819130646c2518121c21b948ae922d64c435b162ec807b4035d1bdb47020658c28ca116562ccac421717610898044a886d721dac889822a898ab262da5c4d93201dc80d72260c9a27402bd1c4819aa113c6221e8a8ce4c8dc444f235cd023414a9109d21b59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible1Modes.m1188.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨10,
      wordBlock 18 60 0xc858f235cd023494a926d64a6f232d3116d149bc9291a4b6894cf2536b316d1c8a2326f2d09d095ad25e489b94290d4a51829694aba4316b4c63631ea8ca334606d195b470b51d5c4a56d2c1d4b191494bc446f12a8c4c43135cc846f2318d02b494d126aa529a24b3c8a7a2530d7171a258789bac4587927594a1812c35d0a20a71a531d3434c ++
      wordBlock 18 58 0x4a6a8a4882aa24aac9534494d92c499119aac458f2066252049b6129b2926ca5365326ca312a4cac9471111d125232949aac81db208dc83db2236c899b40f6d044f4236d1c08c59532e511963c42171761c8d3096d62ad84c48831bc8c792471911d64476512da5c5b5b201dc89832689d1b2b47122a8ccc435460ad1c1d4999b1113⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible1Modes.m1188.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨14,
      wordBlock 18 60 0x949d25a1b96b265d94989126b4c9ad726cd22d694eb0355919694b8f21652d635214e59539b38ebac4e40d57595658d5d958cb3a3b6398918b5002d6b4b62e2dc08b7a235e48e5004dd853d645610168405a56d6c1d5b1116d4c8ca02528096a065ad19ab266cca2ec0cd43535441382b4e18166469721662882e8acd5954e58d661e970d662ce ++
      wordBlock 18 45 0xdb5936d7136f14dbca6daa9b6b0b4802d214daf13920137aa5640159025a40169038c90232448c9823dac9490252469b570e62e570763a338f0d4b4a92d8d8d48135b44e7923ad30eba44e4093da255b45574957591691a5b0b56d648cbda3ac98f34a3da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible1Modes.m1188.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨15,
      wordBlock 18 60 0x5765566ce6c0adb9036ed8de01e7a689ebacac0aeb4d1af3cad4854d8b936464d99937614f59158405711167495a1016c1d5b1116d4c6c199b0ad6e101ba816ee91d88076649da4476e51e08d7a102d113b9102e4c9bb112eccabb469ba2b4e0ad38606c215b86074119d195b5442e0ce6c119b9a26eaa6d103b53455c3559879e046ac40ee046 ++
      wordBlock 18 49 0x1ba334dbc56daa76d6ed01bb96b5682b7a2a2b5a56ed2dd01d780bad01db523537025b409da3376c4de9037a6aab4f14e0cd3c3557075662e7668936364dd253da255b45581b5644d6c2d6c1d9da897ad31eba4af68ad4c9b9236ec644f1115646561c1694b7a222b460b94615759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible1Modes.m1188.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨17,
      wordBlock 18 60 0x8f21652d6ad182e5180cb3834d10e40c54851658c62461a68a3b638f3ca5d95ac0aebcf2b5216dd950ce9039aa14e5068ca8ca023a8194a025a8196b4662809aa266ccaaf192d440b5402dcd2b846ee440b9402ec44bb32aed02b42165c85973ca621e98a22d510b833ae1030e68854d118d32b046b440ed4d1b71d03963156563a2b98b3ab103 ++
      wordBlock 18 50 0x96d726daabb6b2b033b407434800d21458401620069001a40c69181a6aa32609491a5b94ad3c6ec8d8e8ce5c1d9a8ac3246149d053a41520463a4196b469928f34a3da2949d25a1b9ad326b5c9b0b66cadac1dab0f6ad2a6bdaab446ed4c9b8076e48dbb19035a514b5858f21a52e32a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible1Modes.m1188.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨21,
      wordBlock 18 60 0xb76575759d891b66ce6c199b1ad6e201bba4741d9d84076201d99276911da8176e51e08d7a101e8807a912b440af40ad076b444ed440b734ae11bb9326e500bb112eccabb40b3280ccc033364cdaa73702cdd875681d8237611bd9d25b963b565762ce6eeb1d195b73cae0cecc2173163d9d65b0466e689baa9b5346dc74d8d33671a74216e046 ++
      wordBlock 18 42 0x76d66edaccdbc9e94bad69752d66c0cdd01d780bab033b4076e02ecc0cf501dd80b9db137a6aab4f1bb076ec8dcd99b535c7ad31eb5c7ae92bd12af6aad11bcdc4b5689d5bc76364761c2e518ccaa353106e40dbb6378079ebacaf3cad485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible1Modes.m1188.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨22,
      wordBlock 18 60 0x94b5a6a81ccaa353100e40c534c1521462461a68a32ce8ed8e3cf29891b302bd40d75759d807b6246d9b3833a4153c464c91a56e32808ea063c2d94a025a3396a065ad19aa266c1d9b32b3300cda0736a9cdc0b3761d444f5280d5c4b6689d9c0b661e972173085cc58f6103d8a2039a215344634c8eaa76085d8d3039631565462ce970d75085 ++
      wordBlock 18 49 0x3662e96d726daacc0cf501dd80b834800d3c435000e20055001910065001a20069031a6aa5246969125b94971126a449b1133260cd99b535cd5d8459a28e8ce5c1d972366a2b0cbd83992149d05913196b469928cbda3da29686e6c2d9b2b66cd2d446f56d1d807763641a52e3c85⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible1Modes.m1188.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨24,
      wordBlock 18 60 0x39b38ebac55d6559635765566cecc11b5035d4d335759d891b66ce2d0b4b5002dc08b7a22dea8bba435400d792368ccdb1336e50e5003ac6d37614e1015636561015c445a101695b5b1116d4ccc2b73280ccc033702cdd875113d4a03608dd8a036300d8118bb03350d5382b4e1833085cc58f6288d8217634cd9c68d5954e58d661ecc40f5085 ++
      wordBlock 18 47 0x169aa4dbc732365a0af5318d4077602e2d200da81392216ccacc19b50f6d491b52f635074e62e4f0d55c1d598b968602d204bb6135b44e48d4d8d936764e4093da255b455d645a4096c2d5b5933712d446f515bd5b4763642d694e518561c1694bccaa353102eaa4d485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible1Modes.m1188.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

theorem span1188 : BetaIrreducible1Modes.m1188.Ranked models[3]! BetaPrefixes.p33 2 12 :=
  ((((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)))))


end Seven.GateBits.BetaIrreducible1Rows6
