module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible9Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible9Rows4

def input0 : Chunk := ⟨0,
      wordBlock 18 60 0x8ad722b648b08e40a9902b6437391226448d91b2646f19304c901e256b496d625e549b1b26e90a01d290b4a5ad29bc4aa1b2ac6caba4300ccc1aa316b4c6353282ccb1b440b9115c4595916764606d195b46d71267649dc5295b4b6954233518d9467651d26123684bda142e870ae1cd288bda402b90bda4b4b250b89a1e498d5281d908ce4c2b ++
      wordBlock 18 60 0x4489940f1846aa240d246a89992268989daa29224a48d29614a58d29e34aa262ad90ab9c31224c48d31bc4c91332648ca0e464491913466491d13476491daa48571226648d91260d4a6752b5c50dcd46f15204d49025240d49125246949435254d4d125364a10ee84992126684b1a12e68689a1cea889922266889d2248589226248d89326268d ++
      wordBlock 18 5 0x998248d1244c128570c813⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible9Modes.m3252.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨1,
      wordBlock 18 60 0x2ae90c02b300ccc488312a0c50031420c528316b4c6ca31c40c73232d2d102e445711616458d91840461191850464411918470b51c604759126364a07929184b0952da5508cd463651b294b4b840ba128085b5a1c2d876521dac8889622338898222b088bda23a5909c242b09282e4b4b930b495ac26879181e499c14670872a22235908ce4ca8 ++
      wordBlock 18 51 0x1122689034999229234a58529634a68829c20ab6431234c91032649199248571236348d9123a54a4012b5c50dcd4902524414912524694c508489a124684a8212e6871421c54871921c68892362b649090242c290dce4c68240b894a825b589792264609ba4290b4a63629cc0a9182a86caa1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible9Modes.m3252.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨3,
      wordBlock 18 60 0x316b4c63531a20c70a31c40c79232b28cb1a458591636459591794461011846461791910464611d6448075203548565226049d25281e4a10129184ad652c644b591463551b2947498407a102e84a0212f685b5a1cd2876b2201d883c6223688982227089bc62ca98b3864236909c2428092a264ac993348942e25c40a635460792635499c14670 ++
      wordBlock 18 58 0x448994d51890349ba2276a8a48d29e34a81e2aa84ab9c31038c48d312a4c6c932400ca8932b251992476a9260d49d3146c95214149025244149125246a122684a8212e6850b61c54871b21cea890b6248d892b62b5c8b59240f19090242c2910b6442e912b644c993344942d25e48981e264409b9c26e90a01d296b4a7302a460aba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible9Modes.m3252.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨7,
      wordBlock 18 60 0x31400c503314acc54b318d8c71031c48c78a3282cca1b32a20cb1b45859163646119185046179191046461195b470b51c60474412235498d926764a07929184b0952da5518d94b4b84bda16d686a621c2d889c2228088ac223a58a9822a888b0962c60908d64270910ae448892b2495ac2ac60c42b4607926704a5654670872a2223592a224ca8 ++
      wordBlock 18 51 0xc8134489a240d26648a40d29214a58d29c20a81e2aa20aa992aa80c99232b25195346649236448e9547085204d49035244d49435254d4c508489a124684b9a1a6086a821c50871521c6088d92248d8932642c291326454b931a0942b252a097922607899102686ca50029cc0ab592b694c4a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible9Modes.m3252.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨8,
      wordBlock 18 60 0x3140cc52b3152cc5ad318d8c6f23286cca8832b28cb0b32c6ccb8a45859165645d51184046161191046461195b471511d64480752674499d9274949dc5281b4a10128584a4612b594b5914636519d946ca51d26101e850ba14a886a621cd287652201d883c62a1b8a9822a888b2a62ce1910ae448892b264cd2250b89b18298d4c42b498d64a88 ++
      wordBlock 18 59 0xc81386b8a240d893064468252009ba229e34aa882aa24aaa12ad90ab9c31234c91332b251792476491daa49835274c51b2547715204d48505244d49435254e10ee86a821c54871921c6c8764a248d8ad922c64903c640f69102e442e9132644ce9334495ad25c489792264409a1b26e90a01d29400a5ad29bc4aa1b2ad64ab612ae90c4a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible9Modes.m3252.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨10,
      wordBlock 18 60 0x246b0942b252a0950026e90a01d280d4a5002a074aa1b2ad84aba4300ccc1aa312a0c5033142cc5283282cca8832c6ccdaa440b9184046141191046461195b46d711c2b4a4612a604ad652da5508cd4b4b848da12f6852a21c2b870b61cd288076203588bda2a888b2b640f290bda4a1b92b264b4b268789b18310ad281d4a5654c2b908ce4c2b ++
      wordBlock 18 56 0x3204d1226911a091aa266489a26276489daa29420aa892aa64aaa12ad90cac93344d12364654d1992476491daa488cd2236489d1227648d8d23644a4012b5c508d942765214149135250d4953533494d1284992126684b1a12e68689a1cea8764a22648899a2274892022488893262b6490dce44c99152e4c1324078902e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible9Modes.m3252.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨14,
      wordBlock 18 60 0x470b5267649d2527714b58d4033508cd463651d25495b52d2d902e641d990ad646a99992666559a6666d719b9c66e91a01d681d1a07668265a81d6a215a99d6a991aa666ae91ada5700cdc99272d2e905ea41b2906ea41da911aa446e94eea5b5a9cd2a744a9d13a80d6a074a846eada5b03c6c12ab04cec4c9b30aecceab344d281d530ad91ac ++
      wordBlock 18 60 0x69635c446466491a64469991d9248991260d4a9912a664ad712b6451b2546f15204d4c13533494d1365119991268571a48d6ad6dab63705cdc489712a5c9027244dc98272669cb5ba44aa91aaa499a9656a8172a05ea8676a446a9216a489a9236acadab6b6c233b09dac46eb1226c48db12a6c4adb240d102e458591656459d916d646075195b ++
      wordBlock 18 1 0x11a26⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible9Modes.m3252.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨15,
      wordBlock 18 60 0x4898126364a07929184b5912da5500cd4233518d946ca51bc94b4b530b5902e641b994a8661199992668799a6666d719ba4681d9a2706a101a8806a261a9186a991aa666b695c02b700cdc48872201c99272d2e90eea43da911ba51b294a8a54029528a5b5a9c60a72a2a076a846ea670aa462ada5b09c2c440b1422c670b344126704b1814670 ++
      wordBlock 18 44 0x46899a58da4b9aa40da9635179248d912a1e524414a0b69235a5ad6a119aa1b6ad8dab9c705cdc46872141c91072669cb5ba8172a2f6a9236a508ab6b6c233b0ccec4adb1c42c712b3142cdad458d916d6463591910470b51c50471811c6c474411d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible9Modes.m3252.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3252 : BetaIrreducible9Modes.m3252.Ranked models[3]! BetaPrefixes.p331 0 8 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible9Rows4
