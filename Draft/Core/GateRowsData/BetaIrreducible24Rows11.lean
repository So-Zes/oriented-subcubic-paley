module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows11

def input0 : Chunk := ⟨140,
      wordBlock 18 60 0x270b0a01d280d4a11d298d4a63629bc4aa1c2ae8cada5300ccc1ab316b4c631318d8c79232d2ccdaa44079102e44579167645b59181a46079195b470a91c2d4807520354a065281b4a075295b4a8652c644b591402b501cd4631519d948435256d4b4bc40bb10adc446f1366c5b5b1712c83d7211bc8d93402bd01cf4689d1c4b4b4bc42bb211d ++
      wordBlock 18 60 0x2a474c6f13264cca8932b24cd92336accdad44919136645e49181d466491993476a9236448d9926744a5792b64509cd427651e4949935364b111ac52b7215cc89932274c8bd72305c9207248dc94172676c9a37291dd01db40f5d09cf4489d12a744add152f468dd240b495bd2a24901e240b8942c250b4942e25b58971225e489a1b268789b1b ++
      wordBlock 18 12 0xc953117954665523a549d332674d00c74503266489daa29234a4cd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m3244.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨141,
      wordBlock 18 60 0x276b0a500298d8a9182a86caa1c2ac60aba42b694c02b300ccc48831400c63631bc8cb4b440b9115e4634119104656d1990481d52260489c126754a06d2d64500cd4073509c146705210148425210d4b4bc40bb10acc456f1364c52a316d6c5c431712c81d7215bc857b2260c8c034033d01cf4270d122344a8d2d2c95a8470b12c65c447b1716 ++
      wordBlock 18 58 0xc9530c79533641274c26e809d9029234a4c82a878c68831e40ca88330ad126044d991794471891cd248d91236649d392b64509014273519d548d052441491a526414d12c49831266c85732285c8c1b2488c94032688c9a3726f6cac63411ad09cf44add1c434912d2a20942c250b895ac25c48979025e5099902686c9a1e26c789ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m3244.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨142,
      wordBlock 18 60 0x2b694c48831520c5ad318c4c63632a2ccb4b44079102e45b59181e4610119104656d1990480752360498d5267549d2529594ad852c644b5814270518c5467051d21474952101495b530b7102ec446f1300c4d8314a8c5b5b1710c6463201dc81d72119c89832b19d02b7415bd09c34488d12a34689d2a2c95a8298c4aa192ac6529584b19710ae ++
      wordBlock 18 50 0x521149ba027640c91332b24cdad44991136045e511d60476a12264489952275501d54240519d54913526431260c92232548c9a23268dc9a3b2b60d0c0f448bd123744add240f4913d2d24942e258d896d625e409794268789b1826c6c9ba4276509dac28074a500296b4a6362a460aba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m3244.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨143,
      wordBlock 18 60 0x256b0979225e509910268789b1826d709ba4276b0a01d280d4a63629bc4a9182ad84aba4310b4c631318d8c792336a9102e459d91840465691cd4480752260489c1267649d25281d4a10129594b1812d64518c54670519d947495210b102ec4a1b1306c5b5b1710c5c4b20adc847b2260c9a2740add09c34672d1a2497162a8654672c42bb111e ++
      wordBlock 18 60 0x52645274c500c49c2d276a8a4c82a878ada431224c4c931a24c71032440ca8932b24cc2d44981127644d91179245e511992471811cd247589207648d912a604ad9148d052441499252d254d92c49831266c540318d0c85732306c92372500c99c3268dc9a3b2b18d01cb40a9d122744add19c3468dd1b2346f0d244b4b49d2d28911e250b4942e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m3244.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨144,
      wordBlock 18 60 0x29404a505298d4ab182b694c033312a0c4c8316b4ca1b32a2ccb4b459d916d6464411c2a480752035489c12360499c127494a07528404b1812d604b585402b500cd4270519d947485206948405256f10abc446f111dc4c1b1360c52a316d6c5c431712c8983402bd09c34488d12a34672d1a274712d2a2c97164a5614672c5c5b211dc8d8340ab ++
      wordBlock 18 50 0x332a49ca829a20aa8846654979526e8c9daa276b4a4c829a24a91d31a24c71132a20ca8933648cdab44d8117924611919924664d1d60476b52076489d94240523414993c499b18d0c92232548c9a23291dca5672b18cad834913d2d2494a8256b497922644099182686ca01d280d4a11d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m3244.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨145,
      wordBlock 18 60 0x298d8a6f12a460aa1b2ac60ab1b2ae90c02b300ccc488318d8c6f231e48ca8b32d2ccdaa44579167646079195a4656d1cd4499d927494a565295b4b5814073519d946f251d2147495210f102ec42af115bc4c031360c4d9314a8c5c431910c6d732119c857b2364c9bc72749cac672b59d01cf4280d0c034488d15234688d1d234a8b4a56340ab ++
      wordBlock 18 60 0x48071215cc81d32674266489d10276a8a48829a24ada431e44ca8932b24cc2b44d81179245e5118d2466491c2b473491d6047589236448d9926744ad914273509d946f15264b1266c5b4b215cc89932488c95232676c9a232b18cad93448bd12af4676d244f4a89d2d24942e252a095ac258d8971025e4899102686c9a1e26c609b1b26e90a500 ++
      wordBlock 18 5 0x9b62c51189c2b272a0aa88⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m3244.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨146,
      wordBlock 18 60 0x276b0a01d28474a63529bc4ab1b2ad84aba02ae8caba42b694c033306acc42b316a4ca1b4606d1840465691c2a470b51d64480752075489812270499d526f149d25281d4a5652d64500ad4033509c1467051b294749520694c2dc42b3111bc447714a8c5c4b2075c846f2159c8983411bd09c34488d12a346f2d1c4895a82ae84c6324b195474a ++
      wordBlock 18 60 0x276a09daa2ad90c79031e44c9923264cca8832b24cd92336accdad4498117924634919924664d1c60489d1227548d912845508cd46755244d499052d254d92536b7102bc446b1260c5b4b1912c89932305c92032488c94172670c9a23268dcad934035d01d740f2d12b74549d19c3468dd240f4913d2d274b4a250b495ac25c4897902686c9b1b ++
      wordBlock 18 5 0x3254c246a9274c264489992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m3244.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨147,
      wordBlock 18 60 0x276509dac29400a501296b4a9182ac60ab612ae90ada531320c548316b4c6f231c48ca8b32c6ccb4b46441195b466411c64489c1267549d252c644b581427051b2947495210148425256f115bc4c031360c52a316d6c5c431958c81d7211ecad87415bd09c342f0d122344a8d19cb4689d2a2f4b4b25c5919584a5612c65c447b1716c8d8340ab ++
      wordBlock 18 45 0xcca9332ac9ba0276409da829234a6892aa24adad31a24c71131e40c91232a20ca89449991360471891d12476a12076489912276501d94240519d548d0526414d12c49831266c89932488c95232688c9a37468dd244b495b256b4971225e40991026c789ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m3244.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3244 : BetaIrreducible24Modes.m3244.Ranked models[3]! BetaPrefixes.p331 54 62 :=
  ((((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible24Rows11
