module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible20Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible20Rows10

def input0 : Chunk := ⟨121,
      wordBlock 18 60 0xa4602b610b69442701152445a9116b448d01264e1a1b86d721c2a8734a1cec88076203588982227089bc62a1b8ad662ba18b0962c2d900ae4033909c246329282e4ac9c44bb1364c5b5b1910c6463201dc80d72300c8cc32364c9d272771ca4634033d04cf4300d18cb46cad1c2b4749d1dc818d008bc042f01132222f090bc31716c8477474a ++
      wordBlock 18 49 0x250d8758a21ad8ae724772049981d92076a82b5c114204d92840ae102d8499a12e686e721ba48764a1daa8ab322b5c8ae922ce48b59241ab91d2a4b8b9364b106ec43bb1266c5d4b2374d09034913053a01918066481b5c073501d94076b0227008bd823a40932024c90952425ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible20Modes.m3250.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨122,
      wordBlock 18 60 0x116b449921264c4b4b8407a102e848da1280852a21c14870aa201d888d2223688a0222a08a86e2a1c8aa662aa18b0962c2d8b6964033902ae42b0918ca4a0b92d2f102ec42af111bc4d931366c5c4b1756c64631958c80772280c8a832300c8cc32366c9ac72918d00cf4073d05cf4330d12a34749d1d3b4b4b08d802958115224a8bc457b2360 ++
      wordBlock 18 60 0x74542509094344505114344d1285d5a2a0c049981500076481d95076a8233009414258d10cc045001142045281163449131260c4a8b8489a126684a821a9b871b21daa889da26b18a98e402e92d6e4b8bc499b12a0c644f191bc89932548c98db460ad1c47491304d901366052a0191806540199206d7025480952425ad0a4602da510dc044a8 ++
      wordBlock 18 1 0x1d12⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible20Modes.m3250.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨123,
      wordBlock 18 60 0x113244588116b446f212640499212d2e101e840ba128086a721cd287652226088a0222f488e822a1b8a8722ac98ae862c658b2b62da5900ae4033908da427090a02448891bca4a0b92b264cadc407b102ec4d931366c52a32075c827720adc89832270c8a832364c8d9b26f1c9d274033d01cf4270d122346f2d1d274b4b0664023a0116a3474a ++
      wordBlock 18 60 0xc983b48131214e4b89c606f2344d206c1580073481d920930444e9133a84d928499a13a0876aa20ad892362ae48ad722c24902b646f192d6f1266c585b1656c5b4b195ac656f205dc88d3248dc98db2676ca263295bd18db4771d256812f404d9813a0052a018d206568199806d701cd4076501dac089c023640932426f10a6602da5109c044a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible20Modes.m3250.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨124,
      wordBlock 18 60 0x112a044c9113344588116b6101e840ba10ae84a1a12f6852a216d68686e1a9c870aa1dac88076203588982227088a0222b088bda23a089bc62a898aa662c258b0b62ca58b396403390a02463292a264ac9c407b102ec427b1284c5b5b1712c80772075c89832280c8a8322b0c98c72689d00cf4133d12a34632d1a274712056a0199008e8045a8 ++
      wordBlock 18 58 0xc90374611053141d12094371226c606b181bc889b24cdd13341d92094142ba411234491384b1a12e684e82248d8aa72463191a3a46f192e2e4cd5c4a9b1636c62631913c646f2286c8a9b248dca263291bd03d7448dd182b4631d1bc74903d244f491a04bd813a4052a016d60664c1998076502260089c022f60932424cd0a6604270⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible20Modes.m3250.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨125,
      wordBlock 18 60 0x848da128685b5a1b5c872b61cd5888d22236898c62a1c8aa662aa18ab26402b900ce42709132246f29286e4a8992b27102ec4a1b1300c4d931366c5b5b1756c64431918c807720adc83d7211ec89832270c8c032330c8d932366c98c72689ca4634073d05cf4270d0cc346f2d1c2b4712d1d3b4b4b0634022f010bc044c8868722a19c42bb1716 ++
      wordBlock 18 60 0x918442306094204d12134aa109d8a830126604b981306051a01528073481cd5092b42b5c0ad9044ad114004508114a210ad8489a12a68585a1cea88276248d8b19240ae90a1a448991a3a4b5bc499b2374c92372b5cd18c74910d256c1366053a0191806d702260089c022e008bd8236408d9824cd0a46042701133446ca123404b4b8407a102e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible20Modes.m3250.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨140,
      wordBlock 18 60 0x25e489b1b270b0a01d290b4a505296b4a6f12a870aa212ae8cada5306acc42d318c4c7323282ccb0b32c6ccb4b32e2ccdaa45959167645d59195b470a9201d499d9281b4a56d2c64501cd460a519d9474e5256d4b4bc40bb10adc446f1712c5d5b2035c8277211bc84d7215bc857b2364d01cf40add04cf4173d1a27468e26870c632c42bb211d ++
      wordBlock 18 55 0x1199b5266c9912266489ba3270a89daa276b4a50d29634aa992ad90adad31a38ca8944991126644d9119924664d1d12474551daa489912266489d1236448d99274e4a10d2b5c4b39548135214d4943526494993c417b1266c595b2264c8a9b2485c92374276d12a74676d1b2746f1d244f4a89d2c2c902e256b496d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible20Modes.m3250.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨141,
      wordBlock 18 60 0x318d8c6ca31c28ca0b32d2d102e44579161645959167645b5917564610118504634119104656d1990481d52636499d928584a4612d644b6954033501cd427051d39481b5210d495b52d2f102ec42b7112ec4d9b14a8c5b5b1756c8277211ec856f2260c8cc32364ca4634073d02b74173d09c342b0d122344a8d19cb4b4b256a0971626873111e ++
      wordBlock 18 48 0x2a82cc616caa309a9c29634aa232ad90adad31838c910336b51266466611c6a4899923a049d3929984a87148d05254d4990c4a831500c81772480c9217248dc94034910258589636266409ba4270b09dac29400a6362a460aa1b2a870aba42b694c4a831320c50831620c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible20Modes.m3250.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨142,
      wordBlock 18 60 0x29400a9182ae90ada5310b4c50031620c5ad318c4c63632a2ccb0b440b916d646141191046541195b466411c2d48075207548981227048d8126f149d2527714a16129184a8652b594b6954270518c5474952101495bc40bb111bc4a1b1360c5b5b201dc81d7211bc9a272749ca46340b3d04af4173d1a2495a8298c4aa194656310aec8d8340ab ++
      wordBlock 18 47 0x9950318472a8c272b0aaa12ae70ac252b6b4c68e31bd8cdad449111260449911953466612998501d546c95214149435254d4990531b71260c52031528c81772481c92372548d01d7448dd14a34711d244f491b25858963625b58991026460999026c6c9ba428074a42d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible20Modes.m3250.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3250 : BetaIrreducible20Modes.m3250.Ranked models[3]! BetaPrefixes.p331 49 57 :=
  ((((ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible20Rows10
