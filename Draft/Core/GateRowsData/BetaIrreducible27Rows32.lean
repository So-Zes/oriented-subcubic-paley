module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible27Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible27Rows32

def input0 : Chunk := ⟨116,
      wordBlock 18 60 0x112a044e81152445ab116b448d012348495b12648499384a021a1b870aa1c2d872a21cd28898222a088b822a898aa862b618b0962da5908ca42339286e4a8992b224aca930ae4cab9334b10abc44bb115bc4d8316d6c80772135c856726b1d00af4033d09c34370d19cb4748d1d2418d008bc0295810bc044c81152242f092a2f111ec5c5b211d ++
      wordBlock 18 36 0xc9834250d09414258d0a476126684a821ce88a9822a988aa822ae0c40af10eec499b2748d02a74731d1dc41360053a015ad06348191006540195b06648199308bd823a50932025480952429180a564295b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible27Modes.m1066.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨117,
      wordBlock 18 60 0x112a044c9116a448d21256c49928686e1a1e870521ca88734a1dac888d2228088a8222b08a86e2a1c8aa262ac98ae86423390a024a0b9286e4a8992b264aca930ae4cd2c407b102ec446f115bc4a031300c4d9b1710c5d5b22a0c8cc32689c9ac726f1c9cc72749d00af4033d01cf411bd0c0346f2d1dc823600a5604548870b21cd492a2f2360 ++
      wordBlock 18 51 0x3260c051b82508c9d3029001244e1266873aa1daa8aa622acc8b6924ca9c4a831656c5d53215cc89932274c89db2636c9a23274ed03cb4636d19db4710d1c47477104d80136604e9014a8056b018d206440191806540195a0656c199208bd0236608e9024c90952025490a460295910bc84370⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible27Modes.m1066.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨118,
      wordBlock 18 60 0x116b448d21264e12808686e1a9c870aa1ca88734a1d94876b2223588a0222f488e822a1b8ab262b618b0962c658b2b64233909c242b09282e4a1b92a224ac9930ae4c2d9334b10acc42b7111dc4d931712c80772035c81d720adc846f2159c89c322b0c9dc74033d02b74133d09c346f2d1c2b4749d1dc815a80664023a0872b21cd4930ab211d ++
      wordBlock 18 52 0x12143102ac9a30299d113a449138498213a08686a1cea876421daa8aa322a988b3922d648b6924b8bc498312a0c5d4b205dc85732264c9a23268dd03cb4240d182b468dd1dc413a4052a015ac06348195a066481993089c0236408e9023a50932425490a660427010bc844c9115244588116a445ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible27Modes.m1066.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨119,
      wordBlock 18 60 0x1256c499084a02128484bda1ca8872b61cd2876521dac88bda23a08aa262a998aa862c658b2962da590bda4a8892a264ac892b2a4b4b932a24cabc42b7112ec456f1284c4d8316d6c81d720adc82d7211ec85672260c8cc32370d02cf412bd04cf4370d19cb4689d1bcb4748d1d2415a80634019900a56044c8116a21cac90bc3111ec5c5b40ab ++
      wordBlock 18 50 0x8718b268c053b819120a67444ce1240849121244e126684e821cea8aa322a988aa722c648b6924276931ab1266c5cdb205dc9bdb2748d03cb4676d1c474731d1dc413a4053a015ac056b418d20656c22f608dc023a40932025480952429180a66042f210dc044e81152445ad1234048d2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible27Modes.m1066.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨120,
      wordBlock 18 60 0x84a021a1e870b61ca88734a1dac888d622f488bda2a218ab262b618ae862c258b0b62ca58b2b62ce5908da42b090bca4a8892b264aca930b64cd2c407b102ec456f1280c4a1b1360c4d9316d6c5c43201dc80d720adc82d720f5c846722a0c8cc32370c9d2740add02bb411bd04af4133d05cf4370d1a2346f2d1d2419580a56045488735310ae ++
      wordBlock 18 50 0x4e8825088ae7024ed0a50044ed1244e122684a9a1cea876aa2acc8b3922da4932a712a0c5d4b215cc9a372748d1bdb4710d1c47477104d8014a80634819100646019500664822f608d9023a40933425480952425a90a460295b10bc843701132444cd11524454b116a4495b1264a1236⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible27Modes.m1066.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨121,
      wordBlock 18 60 0xa5644270113a04549116a445ab116b448d012348495a1264e12f68686e1b5c870aa1cd2873b21dac888d6226088b8222f48a86e2ac98ae862c258b0b62da5908ca4233909c242f69282e4a1b92b224ac9930b7111bc44bb1300c4c1b1364c5b5b201dc80d7211ec84d72260c89c3402bd00cf4133d09c34632d1d2418d010bc31716c8477474a ++
      wordBlock 18 43 0x250d0953048508ae732708053b815280a16212608499a1ce8873aa1d92876aa2a608ab322b998b6924b8bc41bb1260c499b1336c5d4b215cd1c234710d1dc414e8056b41918066481993089c022e008bd823a408e9424c8093242549096b42918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible27Modes.m1066.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨122,
      wordBlock 18 60 0x952425ad0a4604370112a04549116ac45ad1256c4993848d21280870521c2a870b61ca888a0222a088ac22a1b8a8722a998aa862c258b0b62da5908ce423690ac24a0b9286e4a8892d2e4cabc407b102ec42af111dc4a031712c5d5b201dc80d72119c84d7215ec8cc32364c8d9b26b1d00cf4073d0a034689d1c4b4748065604548870b3211d ++
      wordBlock 18 41 0x146e8708a2a0c04998152806448258d0a67449138499a1daa889da2a888aa822c6492e2e4ca9c417b1266c4a831656c85732264c9a2340a9d04d74676d1c434711d1dc4136004d9814a806460195b0657819920664c236608e942548⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible27Modes.m1066.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨123,
      wordBlock 18 60 0x95242998109c044c91152445a9116b4495b126404992848d212808686e1a1e86a721ca88734a1d94889c222b088e822a1b8a8722ba18b1962ca58b2b64236909c242b09282e4a1b92a224ac992d2e4c2b932b64cd2c40bb10adc456f1284c4d932075c827720adc82d72159c89c32364d00af4033d01cf42b0d1d2415a80664023a0872b3474a ++
      wordBlock 18 41 0x4853123464d900614019800a67444e984e821cea876a21daa8aa222a988b1922ce48b5931260c499b1616c595b201ec8177215cc89db2636c9a374676d1dc4136604e8015ac06348195a066482260089c022f408d9823a408e9424c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible27Modes.m1066.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨124,
      wordBlock 18 60 0x1132444cd1162045ab116b4499012648499384a02128684bda1a1b8687a1a9c870aa1c2d872a222358898222f588bda23a08aa262aa18ab262c658b2962cad8b3964233909c242b090bda4a0b9286e4a8892a264c2d936ab102ec427b111bc5b5b1712c80772075c8277211bc98c72689d00af4033d02b74133d09c34689d1c2815a8066421cac ++
      wordBlock 18 48 0x121424cd19364f268c09634299d1244e12268498212e684e821a1a871b21d92876aa2a608aa322a988ae8e2ca48b6924b8b932a64dabc49131260c4a9b205dc89d32284c8ad32688d0c0f4631052a015ac0635819920664c2260089c022f608e9024c9093342998109c042f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible27Modes.m1066.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1066 : BetaIrreducible27Modes.m1066.Ranked models[3]! BetaPrefixes.p331 44 53 :=
  ((((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))))


end Seven.GateBits.BetaIrreducible27Rows32
