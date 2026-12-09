module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible20Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible20Rows12

def input0 : Chunk := ⟨151,
      wordBlock 18 60 0x2ae64aba4300ccc488312a0c5ad318d8c6ca3282cca1b336a9102e458591656459d9175646101195a4656d1990475912075489c126364a06d28584a56d2b594b5912da5501cd4270518d94749c40bb1280c4d9b14a8c5d5b2075c82b7215ec89832364c8d9b2749c9dc74073d02b74173d0ac34488d12a34749d2d2c9a1c2ae85474ac457b474a ++
      wordBlock 18 53 0x122e4c51032344ca8732a8cd11009daa29234a58d2ad70ab642b6b4c60e31e4512664610d18d2466611d62476a9226648e8129984a87146c951dc54813526414992c41bb1266c52031656c81772234c92032485c92232898cad7340b5d1dc494a8258589792266409b9c26e909c2c276b0a6362a86caa1c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible20Modes.m3250.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨152,
      wordBlock 18 60 0x29414a6f12ac6caba32ae90ada531220c588316b4c63131c28c73232c2ccb1b32e2ccdaa458d9181a461011858466411c2d471b120754898122704a06d28584b695402b509c1460a520694840c407b102ec42b7111bc5b5b1712c80772035c81d7209dc846f2260d00af4033d02b7412bd04cf4270d12a34689d1a38a6312a864c632c42bb211d ++
      wordBlock 18 58 0x4708949835266f1226caa334ac9270a89daa29034a4cd29634ab9c2b094adad31a38c6f13244cca894491112604499112744664d1998474551d92476a9211d48e81299851b2548505244d49925264f1244c49831913c81772286c92072485c92372898d01d740f5d2c2c94a8258d896d625c489792266409a1b26c6c9ba427650a42d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible20Modes.m3250.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨153,
      wordBlock 18 60 0x310b4c508318c4c63631bc8ca0b32d2d102e459d916d645d5918404614118584644119184656d1c14471b1201d48981267649bc528404a4612c644b5914073509c1463151d39481b5210948435256f102ec42b7112ec4a1b1756c64432035c827720adc83d7211ec8d932366ca4634073d02b740aed05cf4270d1a249a1c298c4aa19c42bb111e ++
      wordBlock 18 51 0x9cad2a830aca531844c813332b522e0253a098d029334aa992b094c68e32a24cac9330b5126644d991c6248999236449d392a634ad712ce5501ad46c95234149435254f105ec499b1500c9217248dc940344a9d14034528d24434a892585896d6264409918270b0a01d290b4a5002a460aa1c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible20Modes.m3250.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨196,
      wordBlock 18 60 0x390b4e48d39614e58d396b4e60a39c28e78a3a408e91a3a830ea1b4cd9936364d9d9374e4e4093c644f6895073549d15611558d9581b5614d59135656d5d545807562445982968435a409691a5ad32302e8c2ba32668cbda34818ea863c228f0b65244949d25286952065c14989126485993366c2d9b354b4293a8713c2a558c5681a8f0aa5234 ++
      wordBlock 18 50 0x2d614b6f62f694d6d635bd8d98336648da2436a24e9923ad2cedad4c0d933464cd9136164f695536455b595b5c5a50d6b4b5b6b634c98dbda3da594b1a5b5c9755264c5993266b4b9ad6e6c252d204b4a92d414b5ad2d8d8b9022e884bdaa35204d71235e48d9133664cda1c36c6cdba3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible20Modes.m3250.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨197,
      wordBlock 18 60 0x2d6b4b6362dc58b9022ee90d71236870dba439234e500396b4e6ca3a408ea0c3a86cea8c3ad70eb9c3ae91302e4cd9936364dd3939024f1953d64541cd52345606d59535656d5c14571515d5459b2969025a56d6b4c8c0ba32268c91a32e68cbda3c628f2b23cea9491252b4970525d94992166a0c9ad326c2c9b34958435a10a523494a126284 ++
      wordBlock 18 60 0x8f154d11e36a70e9908d322602b2d214b4a82d2b4b5852dcd8bda535600d6d635cd8d9903688cda8c3a82ceb4b3b6b530364c1d933464cd91360e4e449536455b59574e564495b4b56d7163645a40169185a50d6b5b5b6b633a08d21636d68dbda3a648f2963da58f6b6527094b1a5b4b96d725ba4982b662c09911664c89a82e6b4b9b1966cea ++
      wordBlock 18 1 0x13136⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible20Modes.m3250.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨199,
      wordBlock 18 60 0x390b4e48539234e4cd39400e70a39c48e9023ab30eb9c3ae91302e4c99936364d9d937494e5093b6155845563655b45574955d455840573515d54575915d945807566ca5a40969425ad716c2d5b59230ae8c99a32f68d0a63a218ea863ac98f18a3cad8f34a523694a1a52c4952065d94993366c2d2d0a4bba14f589674a5a109695a8ca1a5cd4 ++
      wordBlock 18 54 0x34078d11e94078b5412dcd8b99235858d6d636a24db4c36d70db8936e70e9923b6a930764cc19360e4dc5939124e549524654d11536455859565655c595b5c58d9169185b6a96dac8dbda524696d7260ad99316674a9b0566c259b188b4812d604b6362de48ba212ed84bdaa35204d6f136864dba136e90e01d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible20Modes.m3250.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨203,
      wordBlock 18 60 0x9b2966cea9b654b4812d2a4b5292d6a0bb6135204d71636c6cdba439234e50039634e5ad39b28e9023aa30eb1b3ae3136764dd2539024f1953c6a559d9571155d4558405644d59535656d5d9459b2969025a46969588c91a32668ca0232e68cbda3b618f18a3cd294912527494bc25cd29765264859aa2e6cd22d404d7114f189684294a126a8c ++
      wordBlock 18 58 0x3aa8d570e8f154b6b13a64153605b4aa34c896970b4a82d614b6f62f694d6d635bd8d7713620cd99036a2cda8c36d2cdb6336e70eb4b3b6b533064cd8136d64dc5937714e4493da44f695517355b595b5b5a46169435ad6d6dad8c3ba34a88db3a36f68f696527094b1a56f696a725b5b96d8e62c09911664c89ad2e6ba49b1926c65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible20Modes.m3250.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨204,
      wordBlock 18 60 0x36864db1b37650e01d390b4e48d39334e50039b28eb1b3ae31302e4d8d937494dd2939424f0b53da255845563655b4557115654d595b573515d645765169425a5616b4c5b0b56d628c89a32e68cbda34298ea263b618ee863cd28f3aa3da2948da528694b125a19976526485993366c2d9b2b4b5012d6a4bba135404d71159d2a328694bd25cd4 ++
      wordBlock 18 54 0x3aa8cd01e4dcc53ce52d2a0b7313446cd6f63620cda8b36e24db8c36e70e9823a648e99a3b6a9360e4d85936f64dc4537714e40153645585956d656d7166095a30969035a46169525a6096daa5b6b236f68f35656f696a6e5b5c980b660ad9931664c99ad2e6c159b094b4812d604b6362e884bb612f6a8d913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible20Modes.m3250.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3250 : BetaIrreducible20Modes.m3250.Ranked models[3]! BetaPrefixes.p331 65 73 :=
  ((((ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible20Rows12
