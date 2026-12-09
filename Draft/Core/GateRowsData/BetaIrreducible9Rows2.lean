module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible9Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible9Rows2

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0x14dd053841552456f11634458d21654c595b166485d9418d1063a41932465851963465ad19b2868c21a6686b5c8c0ba32268cb1a32e68ea263aa18f0b63cd28f38a503394a02548195b465a1b96a26601d98a0262859923666ca9a86e6ac99b0b66cadac1bab076ac3bab0f6ad326b500ae40abc64af3aad11bb5112d4c1b5326d6d1b846ae6ca ++
      wordBlock 18 46 0x9585ad05eb611835850dbc4579416d7069431ad2e32858d21636f18f0963ca594b1a56d69682e5a999704e602d982b6668d9a82eb676adbc6d246b511ad674b5b5ae503b9c2ae900ba40ee918bb1b2ed2a0cb9832f60d30434e90d6b439820e6483b6114bd85344⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible9Modes.m2523.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0x6e649ba666ea25baa1741d9d24476101d88176649da6476a25dd94782b5e19d79235e8407a201e8857a609e99aac1bab076ac3bab440ad11ab500ae40abceaaf44ad076b446ed133b49d2d444b5306d4c9b540ed913b7346e11bb9102e4c9b9b2ae902bb1933280ccd933481cdc4b3749ce40b3b61d44cf515bd4c0f5749d82b76285d8c0b6364 ++
      wordBlock 18 57 0x1d85eb94af32b56c2d5d446b417ae303ce217612b6e215bda576119da5c786b1e5ad7ae29edaa7b6b6b0f2acbdab528adbc6b6f6af386d246b511ad6d6b5bdae503ba40eece2bb3ab3285cca833771d456752b0d5c435754d656f5b1bd6d335b5cd8c0f654cd9a23695bdad6db06e6c1d9b0ad6c6b5b2666d2a5b8466e201b881⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible9Modes.m2523.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0x14e1053a41530454c91634459431654c599217650638418e9064c919530658d196b466ca1a30869821a6486b5c8c0ba32368cb1a34818ea263aa18eb863c2d8f38a3cea94a02548195b465a1b96a26601d98a02648d99b2a6a1b9ab266aca9b2b730a9ccc033364cda273712d446f5133d456f5173d52075712d5d475913d82b7648dd9a37670a ++
      wordBlock 18 52 0x9407a5616d940c554315e5058d616d70654b1b6aa30f68dbc636f68eb9a3c258f38652c695b5a5a0b980b66a889b0566c25cca173480cd21734a8cdac73771d45675503d5c43574cd5d535774d6d335b5cd8c0f6488d9a236903dad2c32e60cbd834c10d3a435ad0e30839820e6483b6114d105374⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible9Modes.m2523.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x3686cdb1b36e90dd9438074e50039634e5ad39c28e71239e28e91a3ac68eb8c3ae71302e4c91932664d8d936764dd2538404e1193c644f585503354911563655d4557715604d59435654d5c5457191624459d25681d5a1016c2d5b59330a9ccd933481cd2a73712ced87511bd44cf5374d52075712d827760add85736285d8c0b6344d9a27668d ++
      wordBlock 18 58 0x2e614d01ed84acb0362f694e5033a82ceb8a3b6a8edad4c0d9306e4c1d93a664ed913c60558595656561195b4c56d715d535983569435ad2f3285cd21736b1ce2073a89cea875489d55275710d5d535881d6a275b5cd8c0f6549d9a236885da40f6a89dad2f6b592d400b5ad2d8d8b7122e408bba22f688d033358d8d71235e48d913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible9Modes.m2523.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x318d8c6ca31c28c73232c2ccb1b32d2d161645959167645b59181e4610119104656d1c2d471912636499c127494a07528404a16129594a56d2c254b0b52c644b5852da5519d946ca51bc947495206d495b536aa128084bda1a1b86d721cd2876521dac888d6223688982228088a8222f68b2962cad8b6964233909c242f69282e4a8992d2e4cd2 ++
      wordBlock 18 59 0x9ae649e364d53268989ba249835274c9304e4cd1250aca48d29420a58d2ad70ab642ae70c6f131c411c60476a9281e51b2547715204d48505244149135254e126684a8212e686d921cea8764a1daa88b9a2a888ad724235250b894a82585896d625c489a1e26e709ba429400a5ad298d4a6f12a86cab182ae90c42b31220c4a831420c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible9Modes.m1065.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x4b1812d644b6954636519c1467651b2946f251d2548405256d4c2b530b54daa64079902e641b99076646b19840661419918666499b5c68075a035681d9a09d682d5a19d6a161a9186a991aa896aa85ab596ae91c02b700cdca8872d2e902ea41ba90eea446e94a8a54029c54a71929cd2a8076a076a846eada5b00cec076b04cec488b12a2c4c9 ++
      wordBlock 18 50 0x534419aa0a90351d1247649267451b2546f151c2948135244149535364991aa669819a666aa21ab9c705cdc850724429c60a76aaa48da9422ada4b1226c48db142ec52bb32b6cd10b344d165645b59181e4614119104656d1c2d475911dac498d9267049d25281d4a10128584a4612c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible9Modes.m1065.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x8e9424c9096b429180a56c427010bc84488112a044c91152445ad1256c4992848da12808686e1ca88734a1d948898222708a86e2a898aa862ac98b0962da5908ce427090bca4a0b92a264ac992b2a4b4b930ae4cad9334a902ea417a906ea446e94a8a54a29cd2a744a9daca8076a035a81daac60ab192ada5b01dac11bb04aec133b1222c4c9 ++
      wordBlock 18 55 0x254c121422b9c93346ccd1049801266053b8185009634299d10dcc49038489a12a084b9a1d648764a2a888aa622aa08ad722ba48b5929446a71429c60a76aaa09da9216a488a9226a48dab6b6c0f1b1226c4a9b133acd10b344c12f604e9014a8056b015ad06358191006460195b066482260089c022f608d9023a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible9Modes.m1065.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0x6a991aa996aa85ab596ad85aba4700cdc076702b5c1ad72649ca8972d2e901ea40ba90eea51029468a52a29500a54a29c54a734a9d94a76b2a01da80d6a076a83c6a11ba9102a4c9ab182c02bb00cec076b03cac11bb04cec468b1326c500b14a3101ec40bb10adc45731364c5c43201dc80d7211bc8cc32364d00cf4270d1a2746cad1bcb4749 ++
      wordBlock 18 49 0x19aa0b3143270866981aa887244dc99a7282e9c60a73aa9daaa9422ada4b03c6c4e9b3442cd13b36b7102dc499b12a0c5b4b16f6c85732235c8a172363c8dd32688c9a3726f6d0c0b4636d1c434771641b991ad66141985866261999266d719ba468075a0b568675a8406a161a918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible9Modes.m1065.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span2523 : BetaIrreducible9Modes.m2523.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span1065 : BetaIrreducible9Modes.m1065.Ranked models[3]! BetaPrefixes.p33 0 4 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)))


end Seven.GateBits.BetaIrreducible9Rows2
