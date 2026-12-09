module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows6

def input0 : Chunk := ⟨22,
      wordBlock 18 60 0x458d916d646441195a4656d1b5c47351203548d812635498d927494a065281d4a5652a194b0b52d60518d946ca51bc94c2d536a9901e652a19880666499b5c67651a01d6a461a9586a865ab596ae91c48872201c88372649ca8972d2e902ea446e94a8a54029910a734a9cd5a76b2a01da83daa11ba9336a500b02aec0f5b12a2c4c9642b9ca8b ++
      wordBlock 18 60 0x52b254d1066d819ba269521a549b1c42c71145e491a1e473491cd5475811d624ad9146c95240d49105244d91aa64e9195ac6656da48d6a56daa886ad81ada471521c95a72d25cb4a72d6e90aba4bda9300a52ba96d2a5c42a01ea82b6a2f6a9216a488a9236acadab692c489b1236c4adb140ec5a9b1bc6c903b2442ccadb3442cd1344079102e ++
      wordBlock 18 5 0x12acca9a22a6cc49b352a1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m3244.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨23,
      wordBlock 18 60 0x4a4612c2d4b1812d614b5914033509c14670519d946ca51d254842530b5911e646b1984066441991866649999366d719ba467651a01d681d9a11d68981aa606ad65aba36ae91ada5700cdc076706a9c27072649c993a43da911ba44769440a5c5a9cd0a7442a076a846ea260a8bc2a440a9322a918b01dac270b0bc2c500b19c94c2aa8476c4c8 ++
      wordBlock 18 52 0x695312acc52b2595ab715251a1b470ad1daa4a98146c951bc549105244d4b49533499260669819a6669101a5ad716adc5ad7244dc95a72d25cb4aa499a9276a5b4a9712a99c2c505b19c2c8d0b2442cd13b345516d645c59181b463411910464611c2a473511d64476b12635499c127494a0752840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m3244.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 18 60 0x475912360498d526764a06d2c2d4b1912d614b5912da5519d947495210d4b4b530b5901e640b9915e646ad94a866461995866649999366871a01d680d5a0736a461a9586a991aa896ad85aba36b695c03371221c88072649c99372a25cb4ba446e94a8a54029910a8076a073a81daa119a846eac64ab696c076470b14632530a9c073a8476c073 ++
      wordBlock 18 55 0x11a6666d819ba269522c710b1c46cd114499913604686d1a1e4758122644a98d2a644b18d49105286d999566999a5ad6a999aa8871521c95b72d25cb5ba499a942da50ba9710a5c4a9c2aa81d2a488a99dac273b0c02c489b122ec4abb1416c5abb16b6c712b3442cd13b36b516764606d181e464411a1c470a91c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m3244.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨25,
      wordBlock 18 60 0x499d526f149d25281b4a56d2b614b1812d64509c14670519d946f251d25474e52101484352d2d4c2b536a9902e652a19880666499a1c66d719ba4681d9a26068e81a8406a991ab596ae81c02b700cdc27071221c88072641c99272a21cb4ba407a9440a52a295a8a76b2a073a81daa270ab192ada5b1222c6f24b195aba1701cea075ab196c073 ++
      wordBlock 18 60 0x69532a688a9b314ac968071a15c71526a01cb1a22cd9044d9916d2471811c65473491d624a9912b644b18d46c95334993a06656d9a6666e81a8456a56dc95a7286dcb4972d6e90ada499a942ea511a96d2a72a29da8a8e82a488a9236a670b02b6c0f1b09cec443b1236c4adb1bc6cca8b32b5102e46101195b465791a1c473512260498d92670⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m3244.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨26,
      wordBlock 18 60 0x489812635498d926754a065281d4a1012a194b1914033518c54670530b54daa652a195a866649999366991a11d68981a3a06a101aa196a981aba06ae8daba4700cdc270716a1c84072641c9927264dca88a40ba90aea446e9440a52a295a8a5b5a9d12a7652a11ba9116a4cdab192ada5b01d6c1abb1222c4c9b16a12c65518c990ae706aea11d ++
      wordBlock 18 47 0x14ac95364ecd90468791c2b4899126744a991423351b2591aa64e81944069115a5ad6a115c240716adc5ada52ba9712a71829da8a9222a48da99c2acadab692c0adb03c6c489b12b6c670b1bc6c712b244ecca8b32b6cd1545b59181b460791990470a91c2d47191201d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m3244.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨27,
      wordBlock 18 60 0x498d928194a07528404a4612a194b1812c644b5914631519c146ca51d39481b521094c2d640799918668719a6468075a0356a461aa196a981aa64700adc033701c9c84072109ca8972d2e902ea42ba90f6a51029716a63429c2ca71929cd2a7356a01da81daa11ea8bc2a4c8a9336a500ab182c076b0bc2c4c9b1336ccd2519c9c073b01cec4c8 ++
      wordBlock 18 60 0x69539a446715394ac966989a95eb1a251912471891cd2474492a604a9912c6351b254910533494d1264981944066449995b665799a60669999b5b69101a8436a56daa1c6a999c44072449c95b72d6e96d2a5c429712a8bdaa48da92b6a670b1226c48db12b6c670b2442ccadb3441102e45b59171646079195b468711b5c470b51d64489812270 ++
      wordBlock 18 1 0x1a54c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m3244.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨42,
      wordBlock 18 60 0xb30b412f6056b416d606358195e06648199308bd4236408d9824c90933425ad0b69442f61132444cd1152c45ab116b4495b1264c4b4b842ba128684bda16d686d721cad880762035883d6223588bda2a1c8ab262da5908ce4a8992d2e902ea42ba911da5b5a9c2ca744aa01da81daa11ba9336ac64b00aec076b06aec4c9b30aa1c2ca8476c073 ++
      wordBlock 18 60 0xb23444ace12c6e179286d9a40a9903c64cd1a40aaa819aa10ecca9b3344191b066541daa09414291d0ad902ba3109cc44ce1210c49031246c4ac91364a1366852ba1d6488d9224858ad922c64902b640ae903d6428690bd646f6932a69266a50ba9444a52ba9712a635a9c2aa81d2ac63ab6b6c032b03c6c273b10aec489b133ac505b1c4ac91b ++
      wordBlock 18 1 0x1ba2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m3244.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨43,
      wordBlock 18 60 0x932025ad0a46042f211b28499012d2e102e84a02128485b5a1b5c872b61cd2876522234888da23a08a86e2a1c8b1962da5900ce4233908da428090bca44a891bca4a8892d2e4ca89334a901ea40ba95a8a5c5a98d0a64429c2ca73429d12a7652a073a9102ac64ab696c075b09c015a80664042f0113221c2c88bc242f0a81d6ac65b01cec4c8 ++
      wordBlock 18 53 0x2506054181b1e0933aa01cb206c1ba4094002ba4109cc490012408491a12b2a136686d9220f688a16236489bda2ac88ad922d64902b640f291b224ace92d6e942ea5b4aa48dab18ec273b1b22c6f0b2102c843b2342c91004bd813a004e9015ac05b5818d206358191806d701d9408d90236608e9023a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m3244.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3244 : BetaIrreducible24Modes.m3244.Ranked models[3]! BetaPrefixes.p331 14 22 :=
  ((((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible24Rows6
