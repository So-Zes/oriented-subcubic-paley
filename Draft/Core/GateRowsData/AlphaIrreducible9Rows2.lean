module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRowsData.Suffix21121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible9Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible9Rows2

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0xce239d38a1417963638a0616b2b1ae7104e9861184acba1e75106e8a615dc6099a28a1695002b5a5c48d0d9b1b374898d933b27495036a1014adac6460ecc6b5c2038807324e991d44c23685010bda544cc2d995b334a83b50f6a2375102a64d500b8c9744b056e11bc2b78d93344e712 ++
      wordBlock 15 60 0x3224664913223645aaac679c4d3da489131326571d0eba8d35b4b0bae334d2b7ad24a1495052b525c44bc89a1936326e8d319274e5034a10d4ad2c2c58c4b58983ab1ab7086e20dcc83a8c774708d214342f494332a325664c2c99ab5116a645505b8c57356e8ae15ec50d8c1b1b0668e ++
      wordBlock 15 15 0xb1b2242ca99b2218a8348d38427326ea2ea66d501b8cb8a131b36716⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible9Modes.m902.check models[1]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 40 0x3224646cd04a15b44c889d96094036815b03da216c489895b13265124c12984850a4a829a19374698c93a7284384690a1a6164cd52b5a58d8b891792343698d9616ac645ac9286e544cac9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible9Modes.m904.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 15 40 0x4e98b58e00f44c898566400c89215b446c89d91b22b5b815b03d8ad417163438a109632c2844ce49d396162c62846930b265615002b5a5c48d0d9ba44c6ca1014adc23685010bda656ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible9Modes.m904.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 15 39 0x113226762364806d02b607b442d89133390b8b26314e94a10a17815a92f226865339295a58c4b58a14342f494332b3266a942d2a005c48dd226764e92a101616ad64846d2a26616ccad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible9Modes.m904.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 15 37 0x295099a1338888d991b40ec856d4292940815b03da15242c089125404ad4171658cb2a2cb889b194ce4b18a5464cac2a0056b4b891ba44cec9d25420295b85010bda656ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible9Modes.m904.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 15 37 0x4cec446ca502216c4808ded2b9267215014c629d294ac15a92e2268654ad2d62850d0bd250ccacc99aa50b4a8016362f246c6cdd226364e92a56d6b2428085ed2a26616ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible9Modes.m904.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨10,
      wordBlock 15 36 0x995281d91322b49582500b624044899449304a612150158552a2ca829b19374698c940d2843585930b0a8015ad2e245e48d0da6364cec9d25616ac64846d0a02544cc2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible9Modes.m904.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨14,
      wordBlock 15 42 0x1a435303d20b73471ba674cd6994bdaa96d912b23773b705b6376c91392b73bb691bd2b7ac6f5adb1ab7086ee8e87ad505b9ab857b143668e60ecc6b5cc93a6475135326e325d12c15b8d93344e712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible9Modes.m904.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨15,
      wordBlock 15 43 0x171b2e88611ad220d6b5c29505ba4ed4bdab6958d2b22571b71526336c6ed92b73bb695bd6b7719583ab84374c6ea3283ad11ea88b5322e31611ec60cc2b5c20388074c943daa805cd2c2b78a031b26712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible9Modes.m904.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨17,
      wordBlock 15 50 0x1cc8d4c5aa0d646ae886285c6e99217254e772d2b5ad31a44b852a4ed4bdab3b5900b9c973b715b64adcd6da44b5a4eb647084ee86e6a60aece2d9d2a87ad11ea991718b08f6286c60cc1d9856b992a9935402e8960adc6018d93344e712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible9Modes.m904.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨21,
      wordBlock 15 42 0x1a44d276a5ed634ac8de2a4c66d952739b691bd2b7ad275adba8baa03719738b30757106e641d465075a88b5322e3160abc23d8c1b1b0671160ecc2b58d6b840774941da88ddc64b9a582b7344e712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible9Modes.m904.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨22,
      wordBlock 15 44 0xaa53a56b5a66b596912ea6dec952f6aa135bdac69591bb9c982db256e752d237a56f58deb49d6c8c2b9dd0d4cdaa037351855b883a1eb7357055e286cd1d9c45856b8807324ee9288dd500c2378c031b26689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible9Modes.m904.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨24,
      wordBlock 15 43 0x149d348d34897b2549daa84d900b23784b71bb6549ceeda203489691bd2b7ad25cc9ba8ba23ac6adc21b88374c75416e8ae0abc2bd8d83388e74e60ecc6b5cc93a647513446ea805c64ba258a031b26749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible9Modes.m904.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨0,
      wordBlock 15 60 0xc6c79d30a8115aa2e266874dd2a6335088a57183830a87088e651dd2c28185e3335a8385118a995540ae6b60a8c5038d873a5942d2a0058d8b891a1b36366e913a4a84052b6b19183b30ad635ae649d323a8985010bda544ccd2a0ed43da88dd4c9b8c9744b056e11bc2b78d93344e712 ++
      wordBlock 15 60 0x44ec8d91a2034ad6b5b006e056c0f689011226256c4c9a4ed4bda9806880d237a56f58deb49285656b0b1a9710343c6c68dd126354ce89d31423295958c0b58d854b1ac708ce215ccaba88774508d61794a1e95112b3a615cca999a341d288d5446a99d540ee68e0a9c2358567142e303 ++
      wordBlock 15 6 0xc8d22748952646ccc92076⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible9Modes.m906.check models[1]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 15 60 0xa9d371b2e7160b5c5418dd33996751280a50b4a8015ad2e245ec8d0d9b1b36466e9132726764e92a00d420295b5ac8c2b58d6b1b57080e201c4839927498e991d44bba4840d0a0217b4ac9992b32b66695076a1bd43daa205448a9935402e89611bc2b785af1406300c6418d93348e712 ++
      wordBlock 15 60 0xd2065034dce27715026c1ba1134ceaa267827488d9912332481d90b5a20644c88d919da34486b5af255ed240ad81bd1016244c4c9a4ed4bda990564eada5636b2b4e890d237a56f591eb492a105614b071732371898393a8a850582ab1b182f399a77190a821634a2395333056671512b ++
      wordBlock 15 6 0x16314c2c9959491ac81e286⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible9Modes.m910.check models[1]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 15 60 0x77190a8254ccc1599c544aea74d508b8d98a831ba6732cea25014a1695002c6c5c48bd91a1b36366e9131b264e4e92a00d40da95b585ac1d9856b1ad7080e241d263a647512ee9210342368501286e544cac9985b325666950dea1ed5122a64d500b9a5744b056e16bc5018c031b26691 ++
      wordBlock 15 60 0x44ec8d91324264c500aa0196b4b1b26768d225ad6b895749cf6b601b40ad81bd1016244c4ad89932b6a56f4c909923499293b52f6a641513ab7b58dab225646ee91e169c6458c8f2a4e695d121a44b48de95bd637ac8f5a4eb5b2a10688cdc6260e4ea2a141636305e616ae141ccd3a99 ++
      wordBlock 15 20 0x236885b206d2d63c6079217481958d52a70b9a8376133ce14446cc01999236406c8903b216b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible9Modes.m912.check models[1]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span902 : AlphaIrreducible9Modes.m902.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input0 (by decide +kernel) h0)

theorem span904 : AlphaIrreducible9Modes.m904.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12)))))

theorem span906 : AlphaIrreducible9Modes.m906.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input13 (by decide +kernel) h13)

theorem span910 : AlphaIrreducible9Modes.m910.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input14 (by decide +kernel) h14)

theorem span912 : AlphaIrreducible9Modes.m912.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input15 (by decide +kernel) h15)


end Seven.GateBits.AlphaIrreducible9Rows2
