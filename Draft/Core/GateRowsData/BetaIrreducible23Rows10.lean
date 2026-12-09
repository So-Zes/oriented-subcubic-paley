module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible23Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible23Rows10

def input0 : Chunk := ⟨8,
      wordBlock 18 60 0x930b24cacc45bb14a9c5c471890c6d67291ad2d3015ad06348195b0664823a40a56c42f6116b61a1b872b61cd2888da22a088ac222f68a86e2a998aa862ae18b0962ca5908da4ac9932b64ceac446f115bc5c4b20b5c846f215bc8a832330c8d9326b1c9dc740add0ac3470ad1cc827b2135b2169110dd31751c8c8015690a36843b486b671691 ++
      wordBlock 18 52 0x12e2e2a9b8aa8c4acc113362ce591b3b1913c646f2366ca46f448dd1a384b8cc8c9816d606d7045a812d2e16d68687220359122246ca92a2e4c2ac52a31716c646340abd1d2a22e68a88f109dc8dd01568075b026f20ab642da210bd0456812d304dac8437a16d186b721c9489bca42f492a324acc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible23Modes.m2368.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 18 60 0xc5c471b59250b49528256b4979226c6c9b9c298d8c42d31420c528316b4c63631c28c73231e28ca0b32c2d16564606d185046161195b471511c6c498d9267649dc5281b4a161295b4b1912d64518d94749530b71712c827720b5c856f2330c9ac740add04af4173d0ac34689d1c2b4732d1d24ad22c55a4ab2332e31464ec45ad1d6cc8c831691 ++
      wordBlock 18 44 0x254b5285bc44b74a8c276549dad29cc5181acad73456926870aba144079102e480d522604b1954033c42bb111ec457b1716c6d73211dcad672b61d2d2cab9c310351813c42772133256a49a1929ec4a91a336b11b594a069295a4b189464a530b31696⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible23Modes.m2368.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 18 60 0x2d6b4bba435400d71235e48e40d39400e58539634e70a39e28ea1b3ac6ceb8c3ae7138404f1913d64559d9575155dc558135610159435654d5d5459d25681b5a10232268ca0232c68ea863ae18f0b63cad8f38a3cea948da52f69734a6ac92e00cd1b54c5ad62069501660de2d014e60e4e50d3d6c5705568039481a6ad93901558032ec8d664e ++
      wordBlock 18 24 0x3a46952748d2a4b5285a16252b09aa64bba335414d7b1380793843540d5601e58919664a8c0ae50359521656919725262862d0b4b500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible23Modes.m2368.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 18 60 0xb847ae246b9136e6ce4f0b53c644f5915636559d9575155dc559435654d5c545755167495a06db06e6c2b5b1ad6e101b8806e609baa16ee91d84076201d99278275e9827a669ea5c7aa25eb8c7ae72b06ead102b4c1ad3a6b500af38abceaaf4aad076b44ced440b5306d500b734ae50058819dc954e50d5c15742d5d8907817ab12bb91213803 ++
      wordBlock 18 23 0x1e4486d205d48179216b5284c81938024ed8d674e5a931b0ab6e10dba636ee8dd1b374ed1d893b41d6d0f5b5416dcd5b7456e0dd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible23Modes.m2368.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 18 60 0xb847ae6ce0cb9833640ce9034e90d6b438c20e60853741530455411650c595316648638419324654919614658d1a56c69821a66a32268ca0232e68ea863ae18f0b63cad948da52f69734a62809a86e6a899ab26b0eead102b500af192bce2af3aabd2ab41dad133b5102dc54b734ae11bb993839431561462c68e88e5c15ac4ac53b41a36abd22 ++
      wordBlock 18 25 0x2b06b8d2a6d274b8474598294ac26a99ad1a2e5080ed8e302b940d6569197252601e9881266ce9ab72b903b41d6d0f5b5116d505b7456e0dd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible23Modes.m2368.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 18 60 0xd847b615ed8a1b6306d9a3b674e6e201b9826e991bba4741d9e19d7a101e8807a609e99a7aa25eb8cac1bab0eead102b4c1ad3a6b500af3aad076b44ced440b5306d500b734ae11bcc2b73300d45cf5280d4c035344d4dd35751d5dc76300d8d13674977256e64ecec8dd0b576241e05eac4af312bccc8350b57a932bd22d5a45d1b5b837b316b ++
      wordBlock 18 30 0x742cee05dcc4bab246b89133286d640f691adad31d8507660ae4c1b942332a0ccd11ba636ee8dd075746cde246ae40ed445b5416dd15b8376e11eb913730abce40f5485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible23Modes.m2368.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 18 60 0xcd9033a40d30434e90d6b438c20e60853741530455411634859431654c634418e1064c91952465851963469821a66a32268cb9a3aa18eb863c2d8f38a3cea94bda5cd298a026a1b9aa2730adcca033300ccd935173d4c035344d5ac75712d5d475771d8277615bd8c03670ad9d2654050e50e3a239481a62c6d42d453b48c81b5691972566206 ++
      wordBlock 18 34 0x9982853700ee8f6488da46c35681ab6634a995bc66a1c9aa33611dda46a32a094ac26a0bd4cc03b631765466ce940d6569199b3a6adccc5bb3569d5217611ed857b6286d9a3b674e0cb1832e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible23Modes.m2368.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 18 60 0xd847b6286d9d38b42d2d400b5ad2ee90d50039400e58539634e70a39e28ea1b3ac6ceb8c3ae7138404f0b53c644f5915636559d9575155dc558405650d5953571515d5459d2730adcca033300ccd935133d45cf5300d4d1356b1d5c4b5751d8277611bd8a0367494c5acb4052e88d5c155983b312bd42d4e4055600f56912ec8cd4054e00d664e ++
      wordBlock 18 31 0x13c65d92213842549d36b5c5a1633344d4ac35330d5cc8bb212ee8cbd22340d4d7b13600cdd9538079302b4c81938024f5a9503558079664a5a00b30abcc5bb3569ced8f5485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible23Modes.m2368.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0x25e489b1b26e70ab1b2ae90c508316b4c70a31cc8c78a3282ccb0b4585916564606d185046161195b470b51c54471b12636499d927714a06d28584a56d2c644b5914636519d94c2d8686e1c2d872b6223688a8222f68aa662aa18ab862c258b29642b090bda4a89932b64cea255a528da90ed0ab2332e3117515193a1c958b388c7b2475b22ad9 ++
      wordBlock 18 47 0xa6f629cc54c6a536b61a9c86d6c9716498c529584b1961b5c909c242f092a2e4b4b930a8c40d3183918138889a2a23252a495a925b44971129bc8a7b12ab64cb4c45b45291a4a5692c624b689464a51ec94dac875b22da2909d242f492a324acc930b09528256b49712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible23Modes.m910.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨1,
      wordBlock 18 60 0x7292dca8c72d3294a9a8376a1b5ab18aad25ab68acdac4585916564606d1850471b1263649dc528584a56d2d64518d94c2d641b991ad662619992669719b9c68275a8586a261aaa1701d9ca89a43ba9528a71529cd2a744aa076a846eac64b03dac12bb04cec468b1326c508b14a2ccea49ec92d2245d454c6c6a669c1b572e311d6c66242c448 ++
      wordBlock 18 44 0x645b91756680d9c036b03d5916b6ac8d1c2c498c526f14b6954daa64079902e642b9a035681d5ab616ae85c033702adca8ba407a902ea447a9d94ab196c02bb36a9460e6ae71c0b5a84cd16d1499c926f24a5692d62519294c2c535a99b596a469c16b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible23Modes.m910.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨3,
      wordBlock 18 60 0x908d24a8c92b324daca52a6a0dda86d6ac62ab496ada2b36b015ad0656c19920a56c4549116b61a1b870b61cad8734a223688a8222b088bda2a998aa862ae18b29642b090bda4a0b92a264c2d932b64ceaa417a90eea446e9468a71529c6ca744aa076ab192c0f6b04aec4c9b1422c528b33aa43b4935b018da08ed0299a8ab66c44810ed2ad22 ++
      wordBlock 18 46 0x614e1a9b8aa6e42b6935a819130664c227608d9844cd888d22b638b3969c95089c24a8b92d2e4daaa447aa01da81d6a0f5ab196c073b122022e6116361c158889a22e68a88e9ceaa84cec06e052a41568056a4291a0a568427410ec0444886b721b59872522da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible23Modes.m910.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨7,
      wordBlock 18 60 0xc5c4726f2641b990ad646b59850662619992669719b9c6a261aa646aa65aaa16ae91c076702b5c1ad72a26906ea43ba911ba51a29c54a71b29cd2a744aa0f6a846eac64b03dac133b11a2c4c9b14a2cceab34ab1712c8277215bc8cc32364c9ac72771d04cf4330d1d25a99a72e3294e9a837b1751d0dd19890686d6c448c8c83416b72932ad22 ++
      wordBlock 18 29 0x1aba1a407ac033b01cf101ec5c5b201dc8477402bd1b2b474a702d6a05ec44ad9b59705adc1b37292dca8c72d32a0dda86d6ac62ab496ada2c437b116ec5a5b16d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible23Modes.m910.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨8,
      wordBlock 18 60 0x936b310dec5a5b26f2d09d015ad06348195b0664822f608d9023a410bd845ad8686e1c2d872b61cd2888da22a088ac222f68a86e2a998aa862ca5908da42b090bda4a0b92a264c2d932b64ceac42b71712c827720b5c846f215bc8a832364c9ac72771d04af4133d05cf4330d1a27470ad1cca4a4c935b043748b38b116bc5d462ad90a36b1691 ++
      wordBlock 18 40 0x111341913089d844cdd193a1d948b6964a8b936ab111ec457b1716c84772360d00af40abd09c3474a0654c2374116361c15c4277112bc8dd01568056a4189008ec0291a0a568427410bd043b011120456886b721c948b68a4c2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible23Modes.m910.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

theorem span2368 : BetaIrreducible23Modes.m2368.Ranked models[3]! BetaPrefixes.p33 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))

theorem span910 : BetaIrreducible23Modes.m910.Ranked models[3]! BetaPrefixes.p33 0 5 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input12 (by decide +kernel) h12))))


end Seven.GateBits.BetaIrreducible23Rows10
