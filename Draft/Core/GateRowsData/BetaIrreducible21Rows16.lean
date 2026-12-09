module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible21Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible21Rows16

def input0 : Chunk := ⟨21,
      wordBlock 18 60 0x78275e19d78911e48579235e8407a109e8807a669ea897ae72b066ac1bab0eeac91ab266ad102b4e9ad402b501af18abceab41ced076b43dad244b49d2d440b53c6d6f1b644ee11db9102e445b9336e505b9b2ae902bb1133280ccc033364ccd9b3681cdaa73702cdd873902ced875113d44cf5173d4a035300d4dd356b1d856f6300d8d736689 ++
      wordBlock 18 30 0x78636d0d6bb3375716d654f614bd92236918da56f6b1b6c2b9b1ad6c999b8806e6a9baa16ee85d076749d1d84376201d88376649d99376911da7476a05db9477651e08d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible21Modes.m2305.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨22,
      wordBlock 18 60 0x17650634418d7063841932464cd1952465851963466ca1a328699a1ad306b5c8c89a32808ca1a32c68cb9a34a98ea063ae18f2b63ce28f3aa5033948da52f494bda5a8196b465af1980766a1b9aa266a8c9ab266acc9b0766ccacc2b73286ccc033364ccd9b36a9cdc0b3761ce40b5113d44cf5284d4c035374d5dc75913d8237611bd9c0b674a ++
      wordBlock 18 30 0x9aa6e52f095bda5a13992226c0dcdcab52b0d5c5b5910d92036880da46032e60d30434e90d6b439820e6a83b610f6883daa14bd8534414e1054c11550459431654c5993⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible21Modes.m2305.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 18 60 0x39e28e91a3a86cea1c3ac6ceb8c3ae71302e4c999362e4d91938404ed853c2d4f1893d62549115631558d956765610159435654d5c44571515d5458075624459d25674a5a06968405a5696b5c5b0756c44cc2b730aecca033286ccc033364ccd9b3481cd2a73761ce40b3b61d444f5173d4a035374d5c475712d5dc7608dd8277611bd856f6300 ++
      wordBlock 18 30 0x36e113c6a561416958d5c5b5b13da460b02e2d400b5ad2dea8b9022ee84bba4340ccd63635e44d9033644cda3336c0cdb1336e50e01d39034e41d39400e58539634e70a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible21Modes.m2305.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x32c2ccb4b458b9165645b59181b461411858464411958471511c6c475511d5c476512636499d929184a56d2c254b1912c654b695467651b29474951d29482b520cd494b530a94daa8487a122e84aa212d68686e1a1c86d721c2c872b21cd2873521d94888da226088ac222f08a8662a998ab862af18ad862c1d8b2962da5909c242f692a2e4b4b ++
      wordBlock 18 41 0xc588466411d125252a1d5c88b8222f488d822a64252a0961625b58971626c6c9b5c26e509b9c29074a43529460a5a529bc4ab1b2ad84aba12ae90c42d31220c508314a0c5a8316b4c632318d8c6ca31c28c73231e28c7aa3282cca33⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible21Modes.m847.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨1,
      wordBlock 18 60 0x4b6954632518d94672519d946f251d29482b520cd494b530a9901e640b9905e641b99850666419992669719b5c66e71a01d681d9a09d682d5a19d68695a8706a261aa646aa85ab596ae85aba4700adc076702adca8b72d2e901ea40ba906ea447a9468a52a29518a734a9cd4a80d6a076a846ea460a9462ada5b03dac12bb04cec468b1422cdaa ++
      wordBlock 18 40 0x5202d4dad64579999a68199aa196ae8dc075705cdca0ba72b6a11ea84d6a51db12a6c4e9b31aaccadb3429161645b59181b464411918465611c2c471511c6c475511d94498c526f14a06d28704a461295b4b0752c254b1912d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible21Modes.m847.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨3,
      wordBlock 18 60 0x1152445a8116b448ca126aa121e848ba12a884b5a1a1b868721b5c870b61cad8734a2236889c222a088ac22a1b8aa662aa18abc62b598ad862c1d8b0962ca58b6964236909c24a0b92a264b4b930aa4cada40ba905ea41ba90eea52a29518a54a29c54a734a9cd4a744a9d94a76b2a01da81d6a11ba9182ac65ab696c02bb01cec4a8b1322cd2a ++
      wordBlock 18 42 0x644c448d1262a12ee875522c9d8b3962d6492d264c8da82d6a19dab396c06bb01d6c0abb06aec489b1336c4e904e5014a8056b418d00634819580656c1990066482260089c022f008bd823a4093c425a50a4602958109c042f61122044c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible21Modes.m847.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨7,
      wordBlock 18 60 0x6ae85aba4700adc033701d9c0ab702b5c1ab721c1c88872a25ca8b72d2e901ea40ba906ea435a90eea446e9468a54629528a71529c6ca734a9d12a76b2a01da80d6a075a83d6a460ab196ada5b03dac133b1322c4c9b1422c528b36ab101ec40bb12a8c4c4316d6c5c4b201dc82d7215bc8a8322b0c8d832364c9bc72761d00af4033d1b2b4732 ++
      wordBlock 18 29 0x1aa19a70b2ada4b1336cc2dc48bb12aec89d32366c99db4328d18cb46f6d1dc9902e646b5985866641999266d719b9c680d5a07568695a8586a1c1a8986a991ab59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible21Modes.m847.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨8,
      wordBlock 18 60 0x115204549116a045ad12328494b126aa121e848ba12d68686e1a1c870b61cad8734a1cd4876521dac888da2260889c222b088bc22a198a86e2a998aa862ae18b0762ca58b696427090aa24a8992a2e4c2a932b64ccac407b102ec42b710aec446f115ec5b5b1712c5c5b201dc80d7211bc856f2270c8ac32761d00cf40abd04cf414bd1a27470a ++
      wordBlock 18 36 0x93d444f01262a2274932371656c5d5b2075c847b2135c8dd32631c99db408dd1dc812d604e5014a8056b419100646019580656c199006648226008bd8236408e902559096942918109c042f61122044c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible21Modes.m847.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨10,
      wordBlock 18 60 0x318d8c6ca31c28c78a3282cca3332c2d162e4595916d64606d18504616119584656d1c2d471b11d54475712631499d926f149dc5281b4a1612c1d4b0952d644b6954632518d946ca51d25474a520ad494b530b54daac407b10adc446f111ec456f115ec4c4316d6c80d720b5c846f2260c89c322a0c8d8326b1c9bc740abd02b7412bd09c342b0 ++
      wordBlock 18 29 0x11d92499994868c8297211ec8d9b26a12546095ad25b589792268709b9426e70a41d290d4a5a52a864aa1b2ac6caba12ae90c42d31220c4a831420c528316a0c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible21Modes.m847.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨14,
      wordBlock 18 60 0x3ad70eb8c3ae71362e4d91936664dd8538404e4093c2d4f1893c644f5893daa558c5567655d4557715604d58335644d59435654d5c44571515d545765166ca59d25674a5a06968405a409691a5a56e322e8c99a32c68cb9a3a818ea863ae18ed863c2a8f2b63ce2948d2523694a0252f6968ce5ad196bc65cd2973525d9498a026a899b0766c8d ++
      wordBlock 18 29 0xd6f64f6b5695894bc26b5b9b274b5002d6b4b7aa2ee84d63635b44d71235e44da3336c4cdb9439034e41d39234e50039614e58d39b28e70a39e28ea1b3a870eb1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible21Modes.m847.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span2305 : BetaIrreducible21Modes.m2305.Ranked models[3]! BetaPrefixes.p33 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)))

theorem span847 : BetaIrreducible21Modes.m847.Ranked models[3]! BetaPrefixes.p33 0 7 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9))))


end Seven.GateBits.BetaIrreducible21Rows16
