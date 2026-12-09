module

public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible36Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible36Rows2

def input0 : Chunk := ⟨3,
      wordBlock 18 60 0x664822f008d8023a008e90295b10bd844c81132445481152445a8116b61a1c870b61cac872b61cd287352223688bc222f68a86e423690bc242f692a264a8b930aa4c2d932b6911ba447a9d12a81d6a076a83d6a0f6a846ea11dab192ac65b01cec076056a418d308e98295a10bd0454d872aa4a8ca83ceac62888c2423092b2e4caaa7452c0f3 ++
      wordBlock 18 48 0x52b814ad0657845ab909d82918872a24aca930aea0f10664c236688bd29d15b133414a9056b818d106564199608d94291a0a574454c116b21ca98734622f28a986427492d324daca44729428a52a69cd1a81c6ac61b10a2c4cbb32aacdac056b418d00634819580656c1990⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible36Modes.m896.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨7,
      wordBlock 18 60 0x666599b59681c5a8186a469ca8a72d32911ca50a294a9a83caac61ab68ac4cbb36b31714c88c32365d08c34274646b59992681d5a0766a991aba16ae91c076706b5ca8972a2e911ba447a9cd2a73529d12a83daa11bab192ac65b03dac4c9c42b7115bc5c4b1716c856f2364d02af40add1a274749d1d29ca8cab18b1711646bac0f3c8577468a ++
      wordBlock 18 39 0x1981eb10af22356a069a95a6a98a9429a56a69d11c8d8b2632d08d342f4d1a3199186a981ca8872d2e9d10ab182ada5b12a316d6c89c326f1d09c346886664daa636ae8e9cd5a7456c4cdc42af2366d1a3b474e642a59818⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible36Modes.m896.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨8,
      wordBlock 18 60 0x56a015ad0634018d20656c19900664822f008bd823a40a560295b1132044c9115204549116b61a1b868721c2c870b61cac872b61cd4888da22f08a86e423692a264a8b930aa4c2d932b710adc42bb111bc447b115bc457b1712c5c5b211bc847740abd02b7474a056a418d308e98295a10bd0454d868661caa908d24a8cc5c464acb932ab215d ++
      wordBlock 18 35 0x44ce116ae4276c81d62c62c99c82918c457340330664f2366d1a3815ae06344199608d94291a1132e1ca988bca2a188a9862da2909d24dacc456716d1c5c532365c99c726f2d02ab4230d09d3474c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible36Modes.m896.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨10,
      wordBlock 18 60 0x250b495a82686c9a1c26c6ca6362a864aa1b2ac64ab1b2ae84c42d316a0c5ad318d9181b4656d1c2d498c526764a06d29584a56d2c644b5914672519d94c2ac42b710aec446f111ec456f115ec5c4b211bc84772360c8d9340abd02b74689d1d27474a256a49711268649b19298c8ab1c4a5692c62519c4942825e589b1c499c528184b597468a ++
      wordBlock 18 31 0xaba6310b32672d1d349a1e498d52da5d1a23468e252a4c5ac31a28cacb45e591959470a126f24a4694630519d14dacc44731714c846b2365c99c726f2d02ab40f3d09d3474c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible36Modes.m896.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨14,
      wordBlock 18 60 0x9734e5d959891a62829a87a6a8a9ab38b4292d0b4b5012d6a4b5ad2ee84bba435400d501358c4d71135e44d79239400ea1b3a870eb1b4e10138424f0a93c624f5893d64558c556365610167495a069681b5a569695b8ca0232868f0aa3c2d8f2b6523494bd252f69734a5cd498a0262849a8726ac99ab30bba335414d7964e10d674e98a195671 ++
      wordBlock 18 34 0x2d411684194a08b42e5a07652332d6a156325a5623c2c94bc26a192d6b8bb632ee98d79539b38ea1e4e40d3d63558d558415745166ce59d35681e5a57632828e9863b638f0ae523594a1652f3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible36Modes.m896.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨15,
      wordBlock 18 60 0xb94113c2a4f0b53c624f1913d624f5915631558d9584059d25681a5a06d68425a56db1ad6e101b8426e201ba646ee85bba4741cdd07676201d8837664de8427a201ea897aa32b440ad402b501b43dad440b5402d501b7352dd12b846ee11db9102e445b9326e4cdb9415384359d3968186c2adbba3741d6d505b7356e11e559c5b1aead106d0f3 ++
      wordBlock 18 22 0x57441e8454f0a1eb5c558c95672761093c2b558d55d145765568466ed8dd84176655e01e7a119eb1cac0aeb1aead40ebc61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible36Modes.m896.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨17,
      wordBlock 18 60 0x8ce9a3b638f0ae52859891a62829aa2abc61af2aae01eb8472e5040cd9033660ce9035a90d6b452f61634859921664c64cd19524695a1a56e32808f0aa3c2d8f2b65234948da528494bda5cd498a026a1b9aa266a8c9ab32b440af18abc64b41ced440b5406dcd2b7352e11bb8476e4c9b94025230b41d6d0f5b7456e11e0ce9a3caaad106d0f3 ++
      wordBlock 18 26 0xaf2a46918ac2aeb1ab97346d0f1b7346e11ab911033a00d6a05990193223cac94bc26a8baf196e4c80cd8c34410e40c544115214624619338695d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible36Modes.m896.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨21,
      wordBlock 18 60 0x7664de8407a109e8807aa25ea8cad402b501af18ad073b43dad500b7352dd12b846ee11db9116e4c9b9336e500cc2b730aecca033300ccc1b3364ccd9b5280d4a135300d5c475712d856f6280d8a136749d9d29b0ab6c6adb8436e20dbba3b41d6d0f5b7356e11ecc2af611ed857b6286d8c1b674e6c6b9b8826e986b441b43ced441d8577668a ++
      wordBlock 18 19 0x33302d9d31e846ad40ee504cca0b5035d4a1757146c6b5b8426ee85bba4741cdd07676101d8807620dd992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible36Modes.m896.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨22,
      wordBlock 18 60 0x8ed8e3c2b948d6528594bce5d959891a62829a87a6a8acc0af3282ccd8f5035d59c75714d807b6246d9b3833660d6a435ad14bd052f61664859931933465491a56e32808f0aa3c2d948da52f49734a628098a126a1b9a8726a8c9ab266acccc2b73280ccc033306ccd935284d4c035712d8477615bd8a136300948c330abd857a3caad8577668a ++
      wordBlock 18 21 0x25cd1cc0bb56f10ce8035a81634059901a5623c2cd5c5835ae0e40c544115214599518918630419338695d8ca0a3a61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible36Modes.m896.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨24,
      wordBlock 18 60 0xccd8f5035d43cf5285d5c53601e2d0a4b5012d6a4b5ad2ee90d50035404d631358d8d79135e48e50039414ea1b3a870eb1b4e1093c2a4f1893c644f589563156101584359d25674a5a06d68425a56f30adcc2bb3280ccc033306ccd933366d4a135300d5c4b615bd8a036284d9a2767492d0a0bba335e5938434f5956818d857b6286d4c13615d ++
      wordBlock 18 17 0x3611ad8a14b5ae358d4e50439a28e6ce3a8793c61558d558415634d5d955a07968465a5773282⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible36Modes.m896.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

theorem span896 : BetaIrreducible36Modes.m896.Ranked models[3]! BetaPrefixes.p33 2 12 :=
  ((((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)))))


end Seven.GateBits.BetaIrreducible36Rows2
