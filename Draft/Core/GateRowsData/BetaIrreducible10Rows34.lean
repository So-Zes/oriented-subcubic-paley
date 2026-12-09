module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows34

def input0 : Chunk := ⟨148,
      wordBlock 18 60 0x29400a5a5296b4a6f12ae90c43331220c4a831400c503314a0c5ad318d8c6f231c28c71231e48ca0b328cccb0b32c6ccb8a458b916d645e51181b4610118504616119104656d1d54476b12674499d926f14a16129184b1912d64519d946ca51d25481b520ad483352103102ec5b5b201dc80d7209dc82b720b5c9a3726f1d1bcb4749250b92d61 ++
      wordBlock 18 52 0x473892d9cd05449426476894cd1c419b46d1253b89ba229034a42529214a58d2aa20ab302ae70c48d32b25166e476491daa49d31294951bc547715204d4850521a149135254f105ec41bb10d6c43bb2076c82972674c9a1726a1d01db40b1d02d740f62507894a8254a097922686c9b1026e90a41d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m1092.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨149,
      wordBlock 18 60 0x26e90a6f12ae90c68831bc8c70a31c40c78a32e291616458b9182e46101185646441195b470b51c54475511dac4a4612c2d4b1912da551d2548335252d495b536ab10adc446f115bc4a0316d6c80772035c827720b5c846f215bc89832270c8c032688c9d874033d046b412bd05cf42a8d0ac342f2d0c034670d1c4347494607926704a0752d61 ++
      wordBlock 18 48 0x2ae311da24a03710eac489b12e625ea89ba229a20aa992abc4ab642ae70c6f132b24cb3245999166e476491daa49d3128464a6752d5c4b6b5466851b2548135214148685254d4c13c444b122ec499b12a0c858f2266c8bdb274cd03ab4113258b8963625e4897ac26c689b9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m1092.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨150,
      wordBlock 18 60 0xc8dd34076d042f4112d044f42f6d0c4f4343250ac94a8254a09b1026e709ba429400ab612ae90c43331220c50331420c50b314a0ca0b328ccca8832c20cb1b46101185046461195b470ad28404a16128704b0952da55206d4833521c1494b5256f101ec40bb111ac8077209dc82b720b5c846f215cc8d934133d052f4173d0dccc42b4a0752959 ++
      wordBlock 18 60 0x473a91da24a0371226c4b9b12eed054c9a16268989ad629220aa882aa60aaa12ac20ab302ad90ab9c31200c4c932b2518d2466491cd24754d1daa476b529494a6752c235202d48135214148685254d4c0b5304d4cd25354f106ec435b10eec444b112ac48bb1246c499b12d6c4c0f1313c4d53208dc829720f6c89932266c89d32276c8bdb2303 ++
      wordBlock 18 4 0x26a80ab8c3284ccaf1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m1092.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨151,
      wordBlock 18 60 0x2a878aba431220c4a831400c528316b4c6f231c48c78a3282cca1b328cccaca32c2ccb1a459511c50471811c64471a11d5447571267449bc527494b0752c254b5652d644b69546ca51bc94749530b54c68c40bb111bc4a0312a8c4c631364c846f215cc89832270c8ac32318c8d8f412bd04cf414bd056f4173d09c34280d0aa342b0d1a249794 ++
      wordBlock 18 47 0x14751533a71226d054f475125ea89a26268d89ba229034a48d29420a58d2ae70c43532b24cb3345e491c58473491daa49d312d5c51b25477153143106ec435b10eec44af1266c5b4b2276d01db4113d0c4f46f1252a0950025c489792290d4a50029460a5a5296b4a6f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m1092.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨152,
      wordBlock 18 60 0x31220c4a831400c508314a0c5ad45859162e459d9181b4656d1c50471511c60471911c68471b11d94499d927494b0952d644b695463551d25481b5252d495b536ab102ec446b12a8c4c031310c4d731364c5b5b201dc827720adc83c7211bc88d72260c89c32280c8a8322b5c8c63268dd00af4033d03cb4173d09c342b0d1d24942e4a0772159 ++
      wordBlock 18 43 0x3102625099280d29034a50829634a68d31a34c6c931bc51646473491d924a6752d5c51b2547715204d4953525cd4c50533494d92c43bb1112c49832076d03c74113d0c4346ced1dc4941e252a09518254a0961625b58979529074a50029694a7a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m1092.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨153,
      wordBlock 18 60 0x29694a5ad2ac6caba4316b4c68831bc8c71031c48ca0b328cccb0b32c6d1616458b9165645b59182e46101184646161185e4635919104998126f14a07928584a46146ca51bc947495210310adc4a0312a8c4c631364c827720adc82d7211bc85732161c89832270c8c632363d00cf414bd056f4270d0a0342b0d1c40942e26878a635499c14670 ++
      wordBlock 18 43 0x942625e89278dc4b9b4153d1d4497aa268989a3629034a42529214a48d29634a7082ad90ab9c313251666459b9186e4664926254a11946c95214148685264949aac41bb10d6c43bb1266c89db26a5c9c2340f1d044c96d625e489b1b26e90a42d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m1092.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨196,
      wordBlock 18 60 0x2d2a4b5ad2e898bba435b44d6f1368ccdb0336c4cdb1b36e50dba4390b4e58539634e5ad39a34e78d3ac6ceb4c3ae70eba44d8b936364d91936664d9d937494dd853c2d4f6893daa558d956d155d2557715604d59035650d59535656d660d5a409691a5a56d6c2d8c89a32c68cb9a32f68f2b63cd28f68a5244949d25a1b9b2166c8d9b2b66cd2 ++
      wordBlock 18 49 0xb5412d614b6f62e8d8bae635224db8439224e4c939a24eb0b4dd0539124f4493d2a559595912566495d125750d678d5a30969435a6096da25b6b632648e9923ac68ed923ca59499252c694d12537494e525ace96d725c1b9754e626498d126a5c9ad2e6b5b9b0966c9d9b308b481⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m1092.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨197,
      wordBlock 18 60 0x35610d71235e48da1b368ccdb0336c6cdba439034e41d39214e58439634e5ad39b28e70239c28eb1b3ae70eba44d8b936364d99936764f1913d64558d95670559d95840561195c44571515c64575515d9459b2969025a4696c2d5b5316d5c8c91a32668ca0232858cb8a32e68cbda33a28eb3a3c2d8f2a252f29765262c29a86e6cad4e11a6285 ++
      wordBlock 18 56 0x2ebd93c5459ea8b5852dbd8bae635b58db3336d2d391256059581e563595912574415d445757168c25a32968d25a6096d445b6556dac5b6b632d28cbaa33a58e9923ac68ed923ca58f5923da594b1a534494e1253949682e5a1396d325b5c9a9926b4b9ad6e6c259b2766dac2d400b6362dc48b7922de88b7aa2e898d500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m1092.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1092 : BetaIrreducible10Modes.m1092.Ranked models[3]! BetaPrefixes.p331 62 70 :=
  ((((ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible10Rows34
