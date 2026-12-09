module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows4

def input0 : Chunk := ⟨0,
      wordBlock 18 60 0x9133646f192bc64ccd240b895ad258d896d625c48979226c6ca01d28474a419290c4a43529414a5a5296b4a6f12a870aa312ac6caba3300ccc5ad318a8c63132c6ccb4b458b916d646069181b470711c2a480752c1d4b6954033519d9474e520cd494b5256d4b4b840ba121e848b212d6870721c2a872b622368a8722a318b0762da5928ce4b4b ++
      wordBlock 18 57 0x981a2606c999226e4ca48529234a4cd2aa24ab6431234c68931b24c9923264cc9ab32a24cb9344d79136445d9919124644d1d12476491daa488d12236489d1236448d9927664b57146c951c4949025240d49135264d4d928499a136685aba1c648764a22668932624cd893d62a648ad722b648b1922ccd910a6442d912a644c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m3268.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨1,
      wordBlock 18 60 0x26e90a51829680a5a5298d8aa1b2a870aba42b694c02b300ccc48831320c5ad318d8ca33440b9162e458d916d645c59191046461195b466411c1c476512075499d929184a56d2d64501cd46ca5210948435252d4b4b840ba121e848ba128084b4216d6870721cd2888d222f688e822a1c8b1962cad900ce423692d2e4cad9334895a825c5a42f0 ++
      wordBlock 18 53 0x14300888b89480266a0a48d29320a81b2b6b4c48d320acc83332440c990326a0cdad44d791364471891d12485792234488d9236448d992b634b5712dad51c4948d0524014910526414a73534494dad8499a136684e821c648899a24c8893c22a638a9922b5c8ad922ba48b5924240913c0902e258b89918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m3268.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨3,
      wordBlock 18 60 0x26d709ba429400a51829684a5a929bc4a7a12ad84aba4310b4c4c8318c4c63631bc8c792458b916d645c59184046441191846d711c2d47571203548981267649d2527614a1c129184b0752d64509c146ca51d254842530b6102e8487a122e84aba12d486d721cd28807622368898226f18b0762cad92b264cad2a864aba1498c61cd48a86642f0 ++
      wordBlock 18 48 0x31074941d26648a48529234a4cd31224c48d31e44c9aa328c4ca8932d25135c44d911992474491d6247649223648d9129004ad9142365234149005244149125344a126685aba1d928933624f58ab322af48ad722ba48b3362d64910b644cd913c24a31240b8942d25e489918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m3268.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨7,
      wordBlock 18 60 0x9090244f092d6c911e264409b1b26e909d9429404a51929680a9182ae90ada531220c4c8316b4c6ca32a2d16d645c59184046441195b466411c6447651207548981267649d2528404ad65427051d25484252521495b52d2e12d084b5a14a885b5a1cd28898222f688d822b598b19640ab91b2a4cd2256a09716316a129584b19622f090bc24a8b ++
      wordBlock 18 58 0x25580c8ab49c0528c890e424c422520096f6266a0a48529234a54829580a6f62aa24adad31234c68931c44c91332640c9a832c4ccdad44d6113604644d1b5b471891d1248d6129004b6b547125232148d05240d49125244d4b5b536b6126684e4213a08520216f686d6e1ba48719222668923624c8893c226f68a9922a8c8b236408b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m3268.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨8,
      wordBlock 18 60 0x2546096d625e489ba428074a41d290b4a50029460a5a129bc4aba4310b4c48831400c548318c4c63631b28c6f232a2ccb1b32d2d162e45b59191046d711d9448075203548d8127494b0752d64518c547495252d495b8407a102e842ba122e848da12d484b5a16d68734a201d888da26f18b0762cad92b264c2d2a864aba14a561474a873522a19 ++
      wordBlock 18 54 0x262a0c41d322ac9daa29214a48d293d4a54831bc4c74931e44c91332648c9aa328c4cb1344d811364473491d62476a9223648d6129004ad91414b508d947aa5240d499252d6e136085aba16f68887a24cd893d62acc8abd22b5c8ae922ccd8b592422e910a6442d9132644cd928c64af192d6c901e240b894a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m3268.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨10,
      wordBlock 18 60 0x29404a50529694a5ad298d8ab612ae8cada5300acc033306acc42d31220c500318a8c792328cd102e44579162e459d9181a46441195b470a9201d48d81267649d252c1d4b1912da5500cd474951d3948335252d495b52d2e101e84872121e848da12a8870721c2a888da22808a8722c1d8b6964033902ae4236912211c2c4a5621c2c92a2e4c2a ++
      wordBlock 18 58 0x2a200c193910d4981b266489b9326e8ca48029220a5482a06cab6431a24c71132648c993326a8cb93459991766466491d12476491daa488d9227448d612366508d947125264d4a738491a126684d9a1c64875921d928899222668907624358a98e2a648ad722b648b1922d64910b494a8256b4962e25c489792264609b1b28474a41d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m3268.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨14,
      wordBlock 18 60 0x45b59181a468711c1c470a91c64499d9281b4a56d2a194b0752c64518a94631519d9482b520c9484352d2d901e6457991ad666499993668719a6466d71a01d680d5a1a56a865aa636a991ada57210dc87372649c993726a9ca8972d2e901ea40ba90aea446e9c2ca744aa4cda93d6a505ab192ada5b03d6c4c9470b14c2a642b9c073a8476c073 ++
      wordBlock 18 47 0x2964645e491992474491daa49d992a314a98d2a644ad9146c9529cd926664ab999ab68991a26669695a5ad6ad6dab5c716b5cb5ba419a90d5a499a951da5c4a9daaa9226a48da99daacadab6b6c0adb02bac113b09dac2f6b1226c48db12b6c6c9b1bc6c913b3409162e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m3268.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨15,
      wordBlock 18 60 0x4b591427051b29474e520ad4833521094b4b640b9911e6457991ad656a198406644199a8668719ba467651a1a5686b5a8806a461aa636a991c033709c1c5a872109c990729cdcb4ba407a9116a52a295a8a5b5a9716a71929d12a7652a065a847aa460a9322a918ab696c2f0b1222c4a8b16a2c672470b12c65519c9c073a447aac65b01cec4c8 ++
      wordBlock 18 36 0x471891cd24a86d2a634a9912c1c523414910529cd4cd264199995b69115a5a56a56daa8c6ad71c5ad72441cdada42b6a48da99dac0ad440b9162e45b591716464411a1c470711c64489812270499d92840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m3268.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3268 : BetaIrreducible18Modes.m3268.Ranked models[3]! BetaPrefixes.p331 0 8 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible18Rows4
