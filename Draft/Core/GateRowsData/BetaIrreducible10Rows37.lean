module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows37

def input0 : Chunk := ⟨222,
      wordBlock 18 60 0x5704d5c44571515d545758d5d945983569025a469695b5b0b56c646c1d9b1a26c6b5b8856e409b992740cdd076742c5d9037644dd99278075e08d78275e0ad78675e9027a609e9927a669e99dac0bab066ac3dab1aaad19ab481ad2a6b4c6ad33ab4e9af192bcd2b4346d11bb51d2dd03b744ae01db832ae485bb32aed027a216b446b5112e11a ++
      wordBlock 18 50 0x6e2d537414f695564655b596d4b5b6b5b1616c695b9857406dd15b7606dd83378635e98dad39abda5b435ae585b9636e5adbb236ecc2bb3aaed0abb4aaedad4d8d936464d99936764dd2537614e4093c2d4f5913da24f6a9563655b4556f155d25575155dc5581b5644d59435654d595b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m1092.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨223,
      wordBlock 18 60 0x4dd2537614e0b9563655b4556f155d25575155dc558465983566ca5a10169025a469b06e6c1d9b1ad6e649ba646ee91d03376101d84676201d99276e51dba478075e09d782b5e15c786b1e1ad7a201e9027a609e9927a669ea5c7ad31eba4ac19ab0f6ad206b4a9ad306b4cead3bad033b444ed11bb511ad4c1b846ee485b9325b846ad11ad074 ++
      wordBlock 18 60 0x56161b83676c2de0a57a82eb585b84ad37414e059391255b2556d656059581e56359661559c2968c26c695ba2674571d17376159da1b76951db1376c6ddb5c76d8ddb847856de18d7a261e9187a629ea1b7ad2deb94ac192b1acad386b4e6ad6b6d05cb4652d489b531ae064b8672e41db90b6e489b92b6e585b9636e5ad4d8b936364d9993676 ++
      wordBlock 18 1 0x1380e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m1092.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨238,
      wordBlock 18 60 0x1520454c11532455411552459031650c59531656c599218910658d196b468851a30869021a468695b1a614699d8c89a32368cb1a32e68e89a3a668eb3a3ae68f34a3da28f6aa5244949d25a1b989126a1b9ad726c2d9b2166c8d9b2b66cca9b34ab066ac1dab466ad206b4a9af40ad033b446ed446b744ae05cb832ae48d948ceb446b41d2dd13 ++
      wordBlock 18 45 0x539c0d3d838850e61454461646c69431a52e3d9294e525b949764a6b5b9ae726c9d9b64ab064af696d05cb435ae064b9036e42dbb236ece2bb4a832460c99832c60cb9832f60d52435610d6b438d20e60839921491052f614d10536314dcc537414e105394⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m1092.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨239,
      wordBlock 18 60 0x14e5054441553055841634858d618910630218d10636418e94648519234654419570658d196b468ca1a46869828c89a322e8c8da32468ca1632e28e89a3a668eb3a3ae68f0b63cad94912527494bda5a1b97652621d98b0a6a1b9b0766c2d9b2366cadac19ab076ad102bc60af192d0f6b446ed500b7152dd10b7652e48dbb1926285b5112e444 ++
      wordBlock 18 51 0x34b514e7058ca975726d8db5172e12b0d214535c18d0e539496b5a5b5c96d8e5d649ad6e6b8c9ae926c9d9b6b2b064ac33ab485ad2b6bda5b4172dc60b8192e40dbb1b2ec8dbb44032660cb1832f60cd9033a50d6b438460e31838d20e35839020e60839920e6a8527414bc8530314d105373⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m1092.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨240,
      wordBlock 18 60 0x18d90638518e9063a519214648d19324654b1957065851963465ac196b632858ea863ac98eb863b618f0b65244949d252809686e5a3396a065a8996b265d949887662449aa226a899b0766c2d9b2366cadac0bab066ac1bab076ac3dab466ad206b4a9ad33ab500af182bc64b41dad440b5206dc54b7442dd94b9236e503195326285ad11ad444 ++
      wordBlock 18 53 0x539c9b63438f11646c639d1950c69031a50e32358c9923af18f0963da594e525b5b975926a999ad2e6c0d9b2766da4ac346bd28af696e40db90b6e51bbb236ed180d3b835610d6b438d10e504524414dd0538414e5053a41511054f115510554b1630458f11640c59131650c59511654c595b189106344⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m1092.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨241,
      wordBlock 18 60 0xe6a852f61530454f115504554916358599219214648d1963465ad1a32869021a64a32268c8da32808cb1a3a818ea863b618f2063cd18f38a523694a0252f296a265ac997652628098b0ab02eac19ab076ac3dab466ad206b4a9ad33ab4e9af192bce1af38abd12b41dad446b7152dd94b8076e485b9236ec44bb40aed12bb46a5cd19ab2ab446 ++
      wordBlock 18 57 0x585eb517a521696e125b9c97572d01eb417add8415118584616440639a1969469001a6aa3a649491a527094b5a5a9996d665b5c9759263829a9926ac29ad926b9c9ae926daab435ad489b531ae09db82b6e19db9036e41db90b6e489b92b6ec54bb172ece2bb3aaed0abb4aaedac0c99832f60d50435ad0e11838d60e4083992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m1092.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨242,
      wordBlock 18 60 0x1550c554b1635859031644c59431654c595b1664863a21952c68c21a32869591a56c69851a654699d8c8ba32368c91a32668cb9a3a818ea263aa18ed863cd28f68a3daa94a0252f69686e5a3396a065a8996b465c139734a62c29aa226c1d9b0b66c859b2366cad9b32ab0f2ac4aab440ad206b4a9ad306b4c9b446ed481b832aed02b744ee11a ++
      wordBlock 18 55 0x2339294e4a639aad1c032761491858461a50c69ad8f096524694b1a52d696d6e5c239754e5d639764a62409ad666b5b9b0966c9d9b6566da2ac0b6b460ad3c6bda5b406ed489b546ee02db82b6e12ab9222e489b9422ec8dbb2b6eda50c99832e60cbd834810d3a435610e11838d60e40839410e60839aa153c45541⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m1092.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨243,
      wordBlock 18 60 0x1650459431654c595b18d1063a419324654b1a56e322e8c8da32468c99a3a268ea063a898ed863c818f34a5244949d25a1b96a065a8996bc65c819765262449aa226b4c9b34ab066ac1bab076ac3bab0f6ad206b4c9ad402bcd1af386bce2af44abd2ab40ced11bb5102d4c9b7112dc54b7192dd94b8172e503bb32aed12bb46858d18f2a66aca ++
      wordBlock 18 58 0x14e72e42bb94ac34a818e5065431a40c694394e525a13969125a9996b3a5b5c975525d649a82e6ac29ad6e6ba29ae926cc29b3aa6daaac192d064b546ee01bb8192e1acb9226e508b942ee51bbb3aaedaabb6b032460c99832c60cb9832f60d3a435490e3445244149d052f614dcc538414e5054f11550c554b1620458f11640c5913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m1092.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1092 : BetaIrreducible10Modes.m1092.Ranked models[3]! BetaPrefixes.p331 86 94 :=
  ((((ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible10Rows37
