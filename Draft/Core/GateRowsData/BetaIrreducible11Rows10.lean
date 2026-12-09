module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible11Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible11Rows10

def input0 : Chunk := ⟨24,
      wordBlock 18 60 0xcdcc8b4062d5a4ba1e350acd4a9356b0d691398d53d224f5a55c2b576b1664c599d168055a36b3322d42a766f22dc48da1b36e90e42d39634e78a39e48eb8c3ae70eba44d8d9367655dc5581b5650d59535656d5c64575916c2d5b1933689cdd27511bd45cf5374d5a276364d9c28bad94e36967b2cc37b516936c8ce7324d93b3691d82d7516b ++
      wordBlock 18 44 0x2ea84bae136a2539825a6096cd25b6556da5cc1bb30eecc4ab32e6cdb58bade59ed4d4e94e66b61322d204d503392353da24f6a956d1cc99b5274d5b47611ad857362442d838b6162dc28b78a3682cda2336c2d36164d9596c155b0956c545b553370a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible11Modes.m1236.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 18 60 0x8744a2b1b252a096d626d709b9c29bc4ab592ad84c488312a0c50831b28c70a31cc8cb0b32d2d165645b591850461611910471511c6c4755126f149dc52c254b69546ca51bc94daa86d721d94876b22260889c222a08aa662aa18b2962da592d2e4cea31920c64e472422b20251a09a5c2ab65189849ac547b2875b22330934a8c448462422320 ++
      wordBlock 18 52 0x31ed51d6b8ab78ab5b31bd91dad51bda1d92876b4946e315a4c56b4636918de4a27623b490ccc942e25e48a635298d8c5ad4656d281d4a56d2d64530ad4c2d8687a223588bda423392b264c2b29ac4a771534aa1a5c86e70a67629ed4aa642ac80ab23319d91cad519214689532b61b1b872421c95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible11Modes.m1560.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 18 60 0x461411910471511c6c476511dac4a4612da551bc94daa64079905e641b99858662619910669719b5c68075a09d68675a8986a461aa996aa85c02b700cdcb4ba407a902ea417a906ea76529daca8076a035ab696c133b1222c528b34a91c906837a916bb15a6c56b4626126b14b29547b2705aec173475b1a1b5a437ac4484624190de6ab66c16b ++
      wordBlock 18 45 0x119536644daa1ba46b2cdada725526364a06d295951d254c2d642b591ac66649aa60a446e9d10a744aac60b1325470a51cc9478a704adc1337282dcb0bab095464851a254cad66359a0f6703c9c1b572b25cacaa4572ad20ab586ad64b152d16164595916d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible11Modes.m1560.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 18 60 0x607818da063782235088d823b408ed4281b0a07428d9108cc43b2110ac4569115ae1ade86c6e1c90874421d128ac6e915ba4572a0dea8566a15bab586ad64052a01910089804270112221d94876b22a998aa862c25909c24a0b933aa4daaa417a906ea54a29d94a80d6ada5b00aec488b34aacdaa8ac82916bb15ac444890cc24b0bb05ce2320 ++
      wordBlock 18 54 0x86e6a919c10ed423741122444a91163622668a9922b64a44ae91acb12b4181306058222690cce43b2b06d4195b06648236408e9045ad8687a22f6908da42f692b2a4c2b932b69cd2a81daa0f1b03dac4c906140185808a80289810ac04528869721b9c871521c6c87552a09da82d6aca5050b4142e055b0181b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible11Modes.m1560.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 18 60 0x661619898664619a5c66e71a03568275a0b56a161a8986a461aa996aa85ab59700adcb4ba40ba905ea41ba9468a52a29528a71529c6ca76b2a01dab696c02bb00cec488b1422cceac407b102ec5b5b201dc82772260c8a8322b0c8cc326f1d00af4133d05cf4270d1c2b47326636ac56bd06d590ee6ab87219d66242c448c8c8190deb05af21b5 ++
      wordBlock 18 23 0x29d10d1a2347497282dcb0bab096aca5c585b16566634998d6703d9c1b5a8566c549c45b311acc46b723a4c8e9741aa641b99850⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible11Modes.m1560.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 18 60 0xa07428d9108cc43b2110ac442d115a4456b86b7a1b1886c6e1c908744a2b1bc45af1690c5e4b23a4c8e9414a8064401918089804270112a21b5c8898222b08aa862ae18ad662ca58b69642709282e4b4b933ab101ec40bb16d6c807722a0c8ac34033d04af4133d05cf4270d1bca2b208ac8f23b4d06d41890111224330c86762320c86d747b2 ++
      wordBlock 18 34 0x8dd018130889623b490ccc18d60656c199208d904549116b61cd288bdb40add1a274749054a0185010ac04528869721c54871b3105ec41bb1656050b8156c0607818da063782235088d8281b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible11Modes.m1560.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨10,
      wordBlock 18 60 0xc8e9741aad06b495282585896d626d709b9c29bc4ab59312a0c50831bc8c70a31cc8ca0b32c2ccb4b458591656461411858464411918471511d9449bc527714a1612c2551b294daac407b102ec5b5b209dc82d722a0c8ac32330c9dc74033d04af4133d05ccc648319391c90c8ed323b5d06d494682697128984b297219d475b3416b3112321b5 ++
      wordBlock 18 33 0x118134654d289d256b4aa1b310acc42d498d9281b4a0752d614b5914c2b530b72159c8d90aaa151cc94ceac417b1616299d8a7b52a990ab20319d9464851939468851a254cadc46b31792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible11Modes.m1560.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨14,
      wordBlock 18 60 0x94d12537498e126a5c9ae70b4052d100b4462e998bb2235100d67435ed138804f2a53cad4f5a5588059a3568035a20233009481a530094c0e5c919744e620598c026b1a2d204d6d135bc4e58539634e70a3ad30eb5c4e4093daa55b4556f15640d59135650d5953571515d948c99a32c68cb9a3b618f3aa6b5c3912158908cc80b5695a36a53b4 ++
      wordBlock 18 41 0xb52835b58ea0b3ad2d3da55585956d65614169188ce8a3c258f6963dad94ac26b4b2d1a253302d0b8b5ad39400eb1b558d956765a07568405a56e3c2d948ce52f698a166a1b2d304b4e92eb84d54135dc538c24f3a93d2a5a609699a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible11Modes.m1560.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨15,
      wordBlock 18 60 0x76241d89176345eacaaf586e0dab856ee15cb9122e54c4e4093da24f6a9575155dc559035644d59435654d5d545765166ca5a469b02e6c1b9b9026ea85bb61740cdd9037644de09d78675e91a7a609ea5cac0bab06eac3bab4a9ad306b4e9af3aabda2b40ced133b7652e485b9236bd694f48968da6c3b9b8c27600eb541b901556917a36ab569 ++
      wordBlock 18 44 0x59c215d1059a213da54f6b569187a461ea1baf696bdadb942168986eb9ab406b500d3846558d956767a102b500b43dad444b734add12b9401398259c29699a744cdd173b9036e585b963538064e2013cad56201668959a3568035a2016885743d9d1b4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible11Modes.m1560.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨17,
      wordBlock 18 60 0x9ac6ebd61b836ae15bb8572e448b9526e54c0c91832660cb9834a90d3a438c20e4083982149d053441520459031650c59531891064851963469828c89a32468ea863b618f3aa3da28f6aa5244949d25d949ad326b5cac1bab0eead206b4a9b5306dc54b7652e4850d01452061a00e3320af5a458131903653b49a932d173b550435698c81abd22 ++
      wordBlock 18 40 0x974423da594ac2b4a8ad4a2bdad162425330b46d033a28f2b6528094bdad076b5102d503b744ee11bb93265344971525d549a9726b8c9ae72e09db8676e40db9616e58d0d0b45233148d8681b94c0e5c919881663009ab6a6b1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible11Modes.m1560.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨21,
      wordBlock 18 60 0xb8572e448b9132e54ccc5a731aacc6b73320ccc8b57946e409b9826ea85d0337640dd91378075e09d7a469e9827a66ab06ead206b4a9ad306bda2b44ced481b5306dc54b8076e485b92373246d49135344d4dd35751d5dc7601dd89136344d9c29ead9af5a6bd6cd5ecb57b46c3b9b8c26eb85d8037a30ad173b90173206d9e29ea4caf48b5691 ++
      wordBlock 18 32 0x7a461ea1b7ad6eb4a8ad4a2bc2daf6b752b0d4cc35636d5bd9ba66b744f668d7604dd953b9036e585b9637306ecc89b32c6ccb99d0f1743d9d1b476241d89176345eacab836ae15b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible11Modes.m1560.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

theorem span1236 : BetaIrreducible11Modes.m1236.Ranked models[3]! BetaPrefixes.p33 11 12 :=
  (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0)

theorem span1560 : BetaIrreducible11Modes.m1560.Ranked models[3]! BetaPrefixes.p33 0 10 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10)))))


end Seven.GateBits.BetaIrreducible11Rows10
