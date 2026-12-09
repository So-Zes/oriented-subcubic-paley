module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible20Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible20Rows4

def input0 : Chunk := ⟨1,
      wordBlock 18 60 0x31220c4a831320c588316b4c63631b28ca0b3286d102e445791616458d9165645d5918504644119184656d199046d711dac489812270498d929184b5914033501cd427051d39481b52d2e101e84a1214a8870521cd2888d2226088a0222b088b8222f68a86e2a1c8b1962cad900ce42709132246f29282e4b4b9334a4cea256a09a1c870b242f0 ++
      wordBlock 18 46 0x273aa446825600a48d29420a58529634c910471a9236448d99274e4a401299851c2947325234149005244149125254d499052d6e126684d9a1c6c873aa2366892362b5b8b59242c0240b8911e252a0961625b58999026e90a500298d8a9182a86caa1c2ae90c033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible20Modes.m3250.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨3,
      wordBlock 18 60 0x2a460aa212ae90c429310b4c4c831420c631318d8c6ca31c28c78a44079102e458d91656459d91716464411918470b51d54476b1201d489c127494a16129184ad652d64518c5474952109495a8407a10ae848da1286870b61cd2880762260889c222e088bda2c258b0b62cad909c244c892b264c2d932b64cd22a864aba1498c5474a8735242f0 ++
      wordBlock 18 50 0x2660894e8266489daa29214a48d292b4ab9c31234c4ad31e44c99232a24cb8944d911952466491d92476a923644a4012b5c4b6914850524014910524494d928489a1266873aa1daa892362acc8ad722ba48b59240f590a1a44299122646f1240b8942d25b58991826e709ba428074a5a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible20Modes.m3250.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨7,
      wordBlock 18 60 0x29404a9182ad64aba42b694c488312a0c4c8314a0c588316b4c6ca32a2ccb0b32c6d1656459d917164610118504616119104646119504656d1d9448d81267649d2527714a4612da551b2946f251d25495b52d2e128485b5a1cd2876522260889c2228088a8222b088b8222f68ad862c65909c244c892d2e4cd2256a097164a5612c6590bc24a8b ++
      wordBlock 18 60 0x29420a58d2a560a9982aa24aa992aa84ab9c312b4c4e831634c711466611b5b471891c6a49cc529404a6612dad50bc1470a51cc947715214148d05244949135246d4943525414b5b8499a12a084d8213a0853a215a885bda1c54871921c6c873aa227688b9a23708923626f68aa322dad90b02437092d6e4dad252a096d6266409b1b26e90a500 ++
      wordBlock 18 11 0x9cea4ae72477132a6d2330911a094e825600973626a70a48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible20Modes.m3250.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨8,
      wordBlock 18 60 0x29bc4aba4310b4c488312a0c508316a4c631318d8c6ca31bc8ca8b440b91616458d916d646441191846541195b470b51cd447651201d48d8127494a4612c2d4b5914631518d946ca51d254772536aa101e840ba10ae848da12f6870b61cd288076223688a0222f488bda2c258b2b642b090bda4ac9930b64cd22a864aba1498c5295851d2a1cd4 ++
      wordBlock 18 51 0x244c1293b4a898313a4c4ed32a6e4c15252009992276a8a48d29420c7313244cc99232e251d62476a929404ad712da4505cd46f151dc549135254e122684d821cea8932624cd8ab322b5c90dc244299132644cd91520902e250b494a82540096d626440991826e709ba4276b0a01d29400a501⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible20Modes.m3250.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨10,
      wordBlock 18 60 0x2a460aa1b2a870ada5300ccc48831400c5ad31c28c7123282cca8b32c2ccb1b32e2ccdaa45859163645959167645d59181b46441191846541195b470a9201d48d812636499d927494a06d29184b6954033519d947498407a102e848da14a886d721c14870aa2234888da22a088ac223608a8722c2d902ae42b09282cc6324a5614632870b24c2a ++
      wordBlock 18 56 0x91dc6240d9103491ab2606899922664c9ba329220a58529634aa242aa24aa992aa84ab643244d1266476a9294051dc548135214d49135250d49938491a126684d9a1c64871b21d92876aa2266889da2481892262b5c8b1924073909da4370915224b8b240b894a825c48991026c6c9b5c28074a03528474a42d29414a5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible20Modes.m3250.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨14,
      wordBlock 18 60 0x4b0952c2d4b1914033518294631519d9474e52069484352d2d4daa640b9906e6427999926664d9a1c669719a6468075a035681cda09d68675aa196a98daa646ae8dada5700cdc0767210dc9927264dca8972d2dcb8ba417a90aea43ba911ba44769c2ca73569d12a8076a073a84d6a4cdab696c06bb046ec12bb04cec4c9642b9c073a8476c073 ++
      wordBlock 18 56 0x53355998269615a58d4499923644a8712a634b39546c951bc54953649999b6469235a5ad6a871ab5c6ad91ab9b7214dc91372609c99a72d6e9266a5c4a9d92a76aaa485a9236a50dab2b6c0aeb09dac489b13a6c50db244eccad45859163645959167645b5917564606d195b470511c2a471911d64499d9281b4a56d2a19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible20Modes.m3250.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨15,
      wordBlock 18 60 0x51b2946f25206d484252d2d902e652a195a8661419898668719a6466a719b5c66e719d94676b1a09d68675a27068e81a9186a661aa646b695c02b700cdc27071221c84272641cb4ba40ba94a8a53a29500a54a29716a64629d94a8176a11ea9102a4c8aa462ada5b01aec076b09c2c2f0b1222c4a8b1bcacd12470b12c6566642a075b01cec4c8 ++
      wordBlock 18 40 0x4a831a58d471a92a1b4a8712a63524414a0b64e81985369115aa1b6aa31ab63716b5c85372441cb5ba718aa48da9422c70ab2442ccad4585916d645c591756468711c6c489c12636499d928404a16129184b5914033509c14636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible20Modes.m3250.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨16,
      wordBlock 18 60 0x530b5902e652a195a8661419898665619a6466a719b9c66e91a01d68275a0b568675a8406a201a9186a661aa196a991aaa16ad65ab616ae91ada5702cdc1ad709c1c99072d2e901ea42ba90eea446e9440a52a29500a54a296d6a6462a01da8176a11ba9102a4cda9402a501b01d6c0abb09c2c440b11a2c488b1326c4cd4b1959990681d5c0ab ++
      wordBlock 18 49 0x2c711b26411260469712ce551b2546f151bd948505244d926064e81aa8c716b5c8507244e9260a6642a48da9422acedb1bc6c903b33b6cdad440b91616458d916d6461411910465411990470b51c54471b11d9448981227048d8126f14a4612a194ad654631518d948405256d4b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible20Modes.m3250.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3250 : BetaIrreducible20Modes.m3250.Ranked models[3]! BetaPrefixes.p331 1 9 :=
  ((((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible20Rows4
