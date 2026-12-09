module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible1Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible1Rows7

def input0 : Chunk := ⟨0,
      wordBlock 18 60 0x2a86caba4300acc03331220c4a831400c5ad318d8c6ca31e28ca1b32c6ccb4b440b91616458d9165645b5918404644119184656d1c5447191201d480d52260489c1263649d25281b4a10129184ad652c644b5914270518d947495206e128084bda14a88734a1dac880762260889c222b08aa862c2d8b2b64033908da427092a264ac9930b64cd2 ++
      wordBlock 18 57 0xc8134489a240d252009992276a8a48d29634aa892aa84ab642ae70c48d3244cc99232b251992476a923644a4012b5c505cd47715204d48505240949135254e126684a8212e6871521c64873aa1d928899a248d893262b5c8ad922d6490902448d9132646f1240b894a8256b496d6264409a1b26e90a03529400a5ad29bc4a918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible1Modes.m3249.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨1,
      wordBlock 18 60 0x51d25481b52101495b530b54daa640b994a8661019850662019898666499a5c669919b5c66e719ba468075a03568675a2606a101a8586a201a9186aa85ab596ad85aba46b695c033709c1c48872649cb4ba417a906ea43ba911ba510294a8a54029528a5b5a9c54a734a9d94a8076a076a846ea440a9402ada5b00cec133b09c2c440b1222c4c9 ++
      wordBlock 18 53 0x11226473aaa40d466491d92476a92a1b51b2546f15204d48505282d9266651a1a48d696b5ab9c711a1c8507244dc99a72d6e9266a817aa48da9422c330b12b6c70ab1c4ac913440b91616458d9167645b5919184656d1b5c470b51c64498d926764a4612b614b0952c2d4b1912d64500cd463651b2946f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible1Modes.m3249.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨3,
      wordBlock 18 60 0xa56c2da5109c044c91152445ad12348495b126484b4b136aa123684a0212f685b5a1a1b872b61d9488076203588a0222a088bda2a998ad862c258b2b62da5900ce427090ac24a0b92b264b4b932b64cd2a40ba905ea41ba90eea446e9440a52a29528a64429c54a71929cd2a8076a035a81daa270aa462ac64b00aec033b04cec270b1326ccd2 ++
      wordBlock 18 51 0x2c813905cea40db2140191306e901daa093a425850a4002b5c0ae90450811b2449031244c49531260a10ee8489a12a084b9a1b64873aa20ad892362b5c8ad922ba4902b646f1a9236c840b240ec913052a015ad05b581910064601992076501dac089c0236408e9024c90952425ad09bc42918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible1Modes.m3249.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨7,
      wordBlock 18 60 0x6a461aaa16ae91ada5700adc033702b5c4a872101c88072649cb4ba40ba90eea446e9440a52a29528a5b5a9c54a734aa01da81daa270a9102a4c9a9402ada5b01dac11bb04cec270b1326c500b1422c6cab334acceac40bb111bc4a031364c5b5b1918c8077209dc82b72280c8a832364c9dc72918cad874033d02b74173d09c342b0d1d274b4b ++
      wordBlock 18 43 0x1c953a963712e664999995b69235a95b705cdc8507244dc95ba499a95ada8676a48da9422a5adb16b6c712c43bb1266c4a8312f6c8bdb248dd244d906e641d994a866101985066161999266e719ba467651a01d681d9a09d68675a2706a161a880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible1Modes.m3249.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨8,
      wordBlock 18 60 0xad642b61109c042f6112a044c91152445ad126484b4b8407a102e848da128084bda14a885b5a1a1b86d721d9488076223688982228088bda2aa18b0962c2d900ae4033908da448891b2a4a1b92a264ac9930b7102ec446f1280c4c031364c52a316d6c64431918c80772260c8a832300c8cc32364c9d272918d00af4033d04cf4488d1b2b4749 ++
      wordBlock 18 58 0x94231226051a01500073481d92076a825000ae9043301140045081244c4cd2133a84d928489a126684a82161686e921cea876aa20ad892362ba4900ba40ad91bc64b5bc499b1913c646f195bc92372636ca2634636d1dc74903d244f495b04bd8136404e9014a8063481918066481d9408980227008bd8236408e9024c9096b42918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible1Modes.m3249.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨10,
      wordBlock 18 60 0x2ae90ada5300ccc4a831420c63631b28ca0b3286ccb0b32c6ccb4b336a9102e45959167645b59184046161191046461195b471511d64480752260489c127494a4612c644b591403351b29474952101495bc40bb111bc52a316d6c5c4b201dc827720adc82d7211bc89c32364c9d272918cad8740add04af4133d05cf42b0d122344a8d1d274b4b ++
      wordBlock 18 54 0x3204d499ac489b205e266489daa2aa84ab642ae70ac252b6b4ca8932b251266466491cd2476491daa48999236451b2547715204d48505250d49535264b106ec43bb1266c52031656c92072485c92372500d19db4913252a09616258d8971225e489a1b26e709ba428074a42d29400a5ad298d8a6f12a460aa1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible1Modes.m3249.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨14,
      wordBlock 18 60 0x35b44d71235e48d9133686cdb1b36e90e40d39214e48d39400e58d396b4e6ca39c28e9023a86ceb4c3ae70eba44c99936364d9d937494e4093c644f689503354911563655b4557495604d58405640d59135656d5c545765166ca5a06d69025b0b632268c8da32668ca0232c68d2063b618f0b63cd28f38a5244949d25d9499216648d9b0b66cd2 ++
      wordBlock 18 52 0x2d504b5852dbd8b99235b58d8133688cda893a648ea893ad2cedad4c0d932264d83939124f4a93da554d9156d6564495b5c58d9168c25a46169435a6096b5b5b6b634c98dbda3c648f69652c694e1254c995bda5b5c9903664899ad2e6b5b9b0566c259b190b4812d2a4b5ad2de48bb612f6a8d636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible1Modes.m3249.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span3249 : BetaIrreducible1Modes.m3249.Ranked models[3]! BetaPrefixes.p33 0 7 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6))))


end Seven.GateBits.BetaIrreducible1Rows7
