module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows33

def input0 : Chunk := ⟨140,
      wordBlock 18 60 0x2585896d625e549b9c26e90a41d290b4a5a5296b4a6f129e94aa1e2ac6caba4310b4c5ad318d4ca0b3286cca3332c2ccb1b45859162e459d916d64656d1c2b499d927494a56d2da5519d947495206d48335252d495bc40bb111ac446f16d6c80d7209dc82d720f1c85732161c8d93268dc9ad740a9d03cb412bd04cb4133d052c942e4a0754c2b ++
      wordBlock 18 53 0x11da249e35280d5260b1226c4b9b214cd1b4494ee268989a3629034a42529234a58529634a68d2a8d8ab642ae70c4c931bc4cb0332c4d1666459b91992473491daa476b5299d51b2548135254d4973533494d92c41bb10d6c43bb1112c444f1246c499b1276c89932276d03c74113d09db4313d1b3895ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m1092.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨141,
      wordBlock 18 60 0x2ae90c488312a0c528316b4c6f231c40c71231cc8c7923282cca3332c2d162e45b59182e461011846461791c50471811c64471a11c6c474411d544a1612c1d4b0952d6451b2946f2521014c2d531a3111bc4c6316d6c846f215bc85732270c8a1722a5c8ac32318c9a23412bd052f415bd05cf4270d0aa342b0d1ac34708d1c409a1e499c14670 ++
      wordBlock 18 36 0x25e88aae63284f1226d054f4353268989a3629034a58d29a20a7082ae7119924a1192d5c5314310d6c43bb1266c8a774113252a09518254a0962e25b58979226e90a41d290b4a43529400a51829694a636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m1092.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨142,
      wordBlock 18 60 0x312a0c503314acc54b3282cca3332c211616458b9165645b591840461411858471511c60471a11c6c4765128704b0752c254b5912da551d25481b520ad4840521c1495b531a3102ec42b71300c4c631364c5b5b201dc827720adc88d72260c89c32280c8a8322b5c8c63268dc9bc740add09c342b0d1a27468dd1d24942e256b09b182ac60c42b ++
      wordBlock 18 39 0x31026d0544942626a8346d129034a58d29a34aa882aa80ab082acc129494b57146c951bc547715204d4953531414d10c417b10d6c43bb1260c81db40f6d0c4346ce252a095282585896d626c6ca41d29694a7a5310ccc488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m1092.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨143,
      wordBlock 18 60 0x296b4ab592ae90c5ad31a20c6f231c40c78a31e48cb0a4585916d6460b91840461191856461611910464611c6c475511d9449d25281e4a1612c644b591463551b2946f251d254840c42b712a8c4c6316d6c80d7209dc82b720b5c85872260c89c32280c8c63268dc9ac72761c9dc740add09c342b0d19c34710d1d24942e4607926704b5854670 ++
      wordBlock 18 48 0x4b6734151292751da2533454d51c489b12e6d1d4497aa26e88a40d29634a59d2aa64aaf12ad90ab9c31234c6f132a24cb3232d251666476a9274c4a1192d5c51b2546f152141486852443105ec41bb10d6c499b1298d03c74171d08d8979226c689b9c26e90a41d290b4a5a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m1092.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨144,
      wordBlock 18 60 0x29400a6362a86cc4a83140cc68831bc8c70831c40c78a31e48ca0b3286cca3332a20cb1b458b91650460b91840461591858470b528584b0952da551bc9494b5352f111bc456f1300c4c6316d6c80772035c827720adc82d7211bc89832270c8a032300c8c632670c9a2340add052f415bd05cf4270d0ac346b0d1c40ab18310ad26704a0754670 ++
      wordBlock 18 44 0x4a637200d26a811da24a03710eac489b12e6d054ca6882aa20aaa02ac20ab3032b251666476491daa476b529494a6752dad5204d4850521a148ca5304d4d53c444f112ac499b12a0c82972266c8bdb26a0c9bdb4112252a0962e258d896d625e489b1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m1092.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨145,
      wordBlock 18 60 0x254a0979225eb09ba429400a6f12a878ab612ae90c43331220c4a83140cc52b31bc8c70a31e28c7923282cca3332b28cb0a32c2d165445e51181b4610118504616119104656d1c6449bc527494a16128704b1912d6451b2946f251d25481b520ad48335210148705252f102ec446f1754c846f215cc9d27411bd04af4133d0dcf474926c60ab18 ++
      wordBlock 18 57 0x12d9c29e30ab4c2ae30c4e9460cd1cea4768b1226c4b9b266425ea89a2626e88a48829420aa882ac20ab302ae70cac945e49182b473491daa49d3129494b57146c95204d4850521a14953533494d92c41bb10d6c43bb1266c4bdb1344c5b4b2264c899b2274c89db22f6c99d326a1c9dd34113d09db4313d1bc4942b252a09500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m1092.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨146,
      wordBlock 18 60 0x316b4c6f231c28c78a32b28cb1a4595116744656d1c2d471411c54471811c64471a11c6c47651267449d2527714a56d2d644b69546ca51d25481b520cd494b5256d4c68c42b7111ac446f115bc4aa31300c4d93201dc827720adc82d7211bc856f2260c8a972330c8d932689c9bc740add03cb412ad05cf4270d0a0342b0d1bcb474925e51281d ++
      wordBlock 18 50 0x45ea91da24a03710ea25ea89ba229034a58d2aa64aaf12ae70c6f132b24cb32466491cd249d312d5c51b2547715204d4953525cd4c50c444b1260c4ca316d2c82372163c9d934113d0c4346f1252a0952825c48979229074a42d290d4a50029460a5a52ae90c42d31220c4a831420c528⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m1092.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨147,
      wordBlock 18 60 0x31e28ca0b3286cca3332c2ccb1b45859162e45b591816460b91840461791c50471811c64471a11d10475511d5c4765126764a07928584b0752c2d4b591481b520ad494b531a31280c4aa31318c4d7316d6c89832270c8a1722b0c8c632670c9a234270d0a0342a8d0bcb4300d0c0b4670d1aa346b0d1c234710256b0ab18499c12959519c31710 ++
      wordBlock 18 43 0x9aa03284d48c9523471226c4b98a40d29634aa882aa80ab082acc0c48031634cac94664929494b57148135254d4c50536b71266c4a8322f6c8d7326a0252a09528258b897922686ca41d290b4a43529694a5ad298d8ab61310ccc4a8316b4c6f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m1092.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1092 : BetaIrreducible10Modes.m1092.Ranked models[3]! BetaPrefixes.p331 54 62 :=
  ((((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible10Rows33
