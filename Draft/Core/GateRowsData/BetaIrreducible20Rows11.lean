module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible20Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible20Rows11

def input0 : Chunk := ⟨143,
      wordBlock 18 60 0x2a884ab992ae90c42d31320c528316a4c631318d8c6f231e48cdaa440b91616458d916764610118504616118d046441195a475911dac48075203548981267649d2529184ad652c254b591463151bc9474952103101ec40bb10adc44bb1286c64431b5cc80772035c82b7211ec89c32364ca46340add09c34672d1a2747722ae85474ac42bb111e ++
      wordBlock 18 59 0x122e051e45499ac817894e8270b49daa2aa64ab642ae70ac2531a38c79132440ca8932e25126644d911992475891daa4899923644ad712da451dc548505234149105264b105ec499b1500c54a31752c92072485c92372736cad7344a9d14034528d1dc74a89d2d24902e258d896d625e48991026e909d94276b0a01d280d4a42d29400a918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible20Modes.m3250.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨144,
      wordBlock 18 60 0x300ccc4a8316b4c70a31cc8ca0b32a2ccb0b32e2ccdaa459d916d646101185046341191046541195b48075226048d81267649d252c254b695402b500cd427051b2947495206d48405256d4b4bc42af111dc44bb1280c4d8314a8c5b5b201dc80d72689ca5634133d05cf42b0d12a34548d19cb4689d1c2b4b4b2ac64c6324a563111ec84772360 ++
      wordBlock 18 48 0x26541199b48b81499bc81789c2a276549daa276b4a48829634a6b12aa64ac252b0b4adad4499919924664d1daa48999294051dc54850526494993c4a831480c92032481c92232505c95234711d244c94a825b589792264409a1b26c6ca01d290b4a50529cc4a9182ae8cada5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible20Modes.m3250.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨145,
      wordBlock 18 60 0x29cc4a9182a86caa1c2ae64aba4300ccc4a831400c63631b28ca1b32a2ccb0b32c6ccdaa44079102e45959167645d59181b464411950471b12360498d9267649d2529184ad652c644b591402b518d946ca51bc947495210f102ec42af111bc52a31756c64432280c8ac32918d01cf412bd05cf42b0d12209a1c2ae8519584a5632360d02af474a ++
      wordBlock 18 48 0x48b912ce451e45499a266489daa2aa64c60e32b24cb894499112664610d18d2476a922644899928434a87147715204d48535254d4992c499b1480c54a31656c92072488c94032548caa872b5cd14a34676d1c474913252a09528258589792264409ba4270b09dac29404a636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible20Modes.m3250.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨146,
      wordBlock 18 60 0x2ad84aba4300ccc42d31220c588316b4c73231e48ca0b3286ccb0b32c6ccc2a336a9181a46101199047191201d480d5207548981227049bc527494a06d2b594b0952d64500cd427051829474951dc948405256b10adc446f1280c4d9314a8c5c4b1b5cc80d7211bc84d72260c8d9326f1c9d2740add04af4133d122344a8d1d24aba1318cb211d ++
      wordBlock 18 56 0x5266f2a8c270a89daa2ad90ab9c2b094ac2d2b6b4c791449111260449911812463491993466611d15475891d92476a923a04a6612b5c51bc547715214149925264f12a0c5d4b205dc92032485c92232898d01d74771d244f4b49250b494a825c489792266409a1b26d709b9c26e909dac28074a11d290b4a50529bc4aa1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible20Modes.m3250.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨147,
      wordBlock 18 60 0x2a460ab612ae90ada531220c4a831420c588316b4c70a31c48ca8b32c2d1656459d916d64616118d046441191846541195b47651207548d81267649d2528404a16129184ad652da551d254842c42af112ec4d8314a8c5b5b2075c847b2771ca463412bd04cf4173d09c342b0d19cb4689d1c2b4712d2d2c9716316a119584a563111ec8d8340ab ++
      wordBlock 18 52 0x273a92b9c26540aa8c32a6cccad33655412bcaa30973626a709cac29320a6b12a560aa892aa64aaa12ae70adad31c44c913336b512664654d199847189226649bd929004a6612c6d51dc548d05254d4990c499b12a0c5cdb205dc9207248dc95234711252a096d6266409b1b26e709d9429400a731⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible20Modes.m3250.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨148,
      wordBlock 18 60 0x2ae90c42d312a0c50031420c5a9318c4c63631e28ca8b336a9102e45859163645b5919104656d201d49d2527714b0952d6451b2946f251d254772c407b102ec446f1360c4d9314a8c5b5b1918c80772035c827720b5c83d722a0c8ac32300c9cc72749ca46340aed046f4133d05cf42b0d1a24a6312a864ab1946561295851d2b10aec8d8340ab ++
      wordBlock 18 56 0x44e1122e444e9123a451e4549825266896f6266489c2d276a8a4cd2aa64ab9c2b094c68e31e44cac932e251360466491d624a5012b5c505cd46c951bc547715244d49535264b12a6c52031500c54a31752c92072485c92372548d12374528d1c474913252a09616258d896d625e489910264609b9c26e909dac28074a731⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible20Modes.m3250.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨149,
      wordBlock 18 60 0x29414a5ad29bc4a9182a86caba4300ccc4c831400c508316b4c6ca31c28ca0b32c6ccc2a336a91656459d9181b461011858463411910465691c2a47591201d480d5226049d25281b4a1012b594b0952d64509c146ca51d25481b5210b111dc44bb16d6c80772035c846f2364ca4634033d04af4133d0bc34672d1d24aba1318cb111ec5c5b211d ++
      wordBlock 18 59 0x1199b48b81499bc5103205ec91034468253a09c2a276a8a40d29320ab9c2b094ac2d2b6b4c791449991364466491993475891d92476a9226648d912b5c51dc548505234149935282f105ec41bb10eec499b1676c5d4b2505c99db2b5cd09034500d14234771d244f4b0bd2d2496d625e489a1b26d709b9c26e909dac28074a03528474a42d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible20Modes.m3250.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨150,
      wordBlock 18 60 0x29414a63629cc4a9182a870aba32b694c033312a0c500314a0c5ad31828c7323282cca8b32e2ccdaa45959167645d59191046541195b470511c54480752360498d9267649d252d64500cd467651d25474e52069495bc40bb10abc446f1280c52a31712c5d5b201dc846f2135d01cf4173d0ac34488d1d274b4b26870c6324a563211dc8d8340ab ++
      wordBlock 18 42 0x4666d499b266489c2a276a89dad29634aa992b6b512644499919924664d1daa4899122664a50147715214d49925264f1266c4a831480c595b2264c92032488c94172548cad734676d1c474913252a09792264409b1b270b0a01d280d4a42d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible20Modes.m3250.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3250 : BetaIrreducible20Modes.m3250.Ranked models[3]! BetaPrefixes.p331 57 65 :=
  ((((ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible20Rows11
