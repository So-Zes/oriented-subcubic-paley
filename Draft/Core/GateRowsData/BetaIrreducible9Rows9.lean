module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible9Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible9Rows9

def input0 : Chunk := ⟨112,
      wordBlock 18 60 0x4d9013a4053b815ad05b58195b0664822f608d8c236408e9024c90952425ad0a67442f610dcc44c9116b448d212d2e102e848da12f685b5a1cad88076203588bda26358a87a2da5900ae42f692b3a4cadc407b102ec42b7111ac4d9316d6c8077209dc846f2364c98d7268dc9ad740add04cf4173d08cf4333d1a27468dd1d274b4b8687a4233 ++
      wordBlock 18 60 0x1344e11aa84e122771c489b2344c9834146e053181d92076a824ad093042ba410c0c4333112a444ad1244c4953133484d928689a1a6686e721cea8764a1daa88266209d89216248d89a362a648ad722ba48b08e40a9906aa468991a3646c991bc64a0e9304f10eec499b1656c644b1913c646b191bc9217281dca217289dca46f4902d244812f6 ++
      wordBlock 18 2 0x744c2303⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible9Modes.m3252.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨113,
      wordBlock 18 60 0x126484b4b840ba128084bda16d687652222588982228088a8222f688e962a1b8b0b62c608b282402b909c2428091a2246ca92d2e4cadc40bb111bc4a031300c4d9314a8c5b5b215bc85732235c8a1722b5c8d8f2364c9a232730ca463411bd05cf4233d0c0b44a8d19c346cad1c434712d2d2c15ac0635823a510bca1a1e872a24233c5c434688 ++
      wordBlock 18 47 0x2508134422b9cc4898126604e881468054001d1009400254c0ad702ba410c0c4508114a0458d1244211ac8489a12a08585a1a2686e92248d89a222b5c8b5931616c607b2233d18db491a04bd814a806460199207650227008bd82363096b42918109c04373112a045ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible9Modes.m3252.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨114,
      wordBlock 18 60 0x1133845ad8407a102e850ba16d68686e1a98870b6201d889c2228088ac223a589bc62a1b8aa222a998aa822aa18ab862c258b1824235909c2428090ac24ac9c407b102ec4a031300c4d9314a8c5b5b1910c8077209dc82b720f1c898322a0c8d932635c9a272749c9dc72918cac634270d0ac3454bd1a374749056b023a51152e1ca892a232159 ++
      wordBlock 18 58 0x69802508121401260054001d1008cc024c1093a4254c0963443301140c45081142c49131254e13a485bda1a6086a821c60871a2402e9132646f191bdb1260c54a31656c5bdb1913caa234635d18db4676d1dc74903d2443491bd256c1364052a014ee05b5819100656c1d940898022700932425ad09bc429180ad844270112a044c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible9Modes.m3252.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨115,
      wordBlock 18 60 0x76b02260089c022f60932425ad0a4602b610b5844270113244549116b4499212b2a101e840ba123684a0212f685b5a1dac88076203588a0222f6898d62a998aa862ac98b2a6423690a024a8992b264cd2c40bb16d6c5d531918c80772280c8a832635c99c3268dc9d272918d02a740add09c34300d0c0b4332d1a3746cad1c43474910bcb1710 ++
      wordBlock 18 53 0x31226c9837409d051b814c6076481daa08c0024ad0ae902da410c004330112b44910133a84d928489a12a086e921cea876aa20ad89236268d8ad722ba48b1922d64900d640ad90902467091a364b8a9334710eec499b1616c607b1898c9d332b64d05c74635d1dc412f6053b8191006460199206d701d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible9Modes.m3252.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨116,
      wordBlock 18 60 0xb6944270112a044c911b284992848da12f6852a216d68686e1a98870ae201d880d6226088a0222b088bda2a1b8aa222a998aa822aa18ab262c258b0b62da5900ae403392b264cad9334b1280c4c0314a8c5b5b201dc827720adc89c322a0c8c032330c9a232918ca5672b18d05cf4270d0c03454bd1bcb4708d1c4018d610bc8454b92a231710 ++
      wordBlock 18 55 0x2119a0744c2508846aa13a2c489b181dd254c12e604e881468054001cd2076481d95076a825000b6b443301142c452b123444d9284076102d8489a126684b9a1daa906aa4670c499b181ec644f191bc98db2708ca0772885caa234636d246f495b04bd814a806460195b0664819950898022f60932429180a6742b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible9Modes.m3252.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨117,
      wordBlock 18 60 0x64401918076501dac08bd8236408e9024c9095242b610b58443731122044a8113244aca840ba123684bda1a9886d721cd28765222f689bc62a1e8a9822a888aa662aa08aa862ca18b2a6402b908da442b91bca4ac9c407b102ec4d9314a8c64431918c8d932689c9d272918cac634033d04cf4173d0c0f44a8d1b2b47491152e1a1e908ce4a88 ++
      wordBlock 18 53 0x1ba2094231226051a0150005e481cd2076481daa0922025000ae9043331140c4508114ac4913133484cea8499a1a268699a1aa086b9a1ba48764a2480892222ba48b6924b8ac48db1266c595316d2c6203191bc88cf2236c89932276c92032488c99d3274cc9dd32880ca4034236d09db491304bd814a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible9Modes.m3252.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨118,
      wordBlock 18 60 0x96b4299d0ad642b610b58442701122044a8116b446ca11bc8495b84a021c2b8734a1d9488076227088a0223a589bc62a998b0962c60900ae4033908d642b091bca4a8992b27111ac446f115bc4a031364c52a31712c82772235c89832280c8a832364c9bc72749d00af40f2d04cf415bd09c34488d1c2b4749056b023a5872a2223592b2a4c2b ++
      wordBlock 18 57 0x1ba20744c2508133444ce91344e11aa86b8a1ba2074401d92076a8233009400254c0ae90450011420458d1244c4b49133aa10ad849821b9c86e921c608764a201b882b6248d8ad72428592e2a4c13933471260c5b4b1913c646f248dc99d3274cca0774235d1dc74913d246c1364052a0179406348195b066481995076502364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible9Modes.m3252.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨119,
      wordBlock 18 60 0x109c044a81132445ad1264a128084bda16d68686e1a98870b6228588bda23a58a86e2a888aa662aa08ab862c258b0b62c608b6964235909c2428091bca4a1b92b264cadc4a031364c52a316d6c88d722a5c8c032364c99c32688ca4632959cac632b59d09c34300d0ccb44a8d152f46cad1c234710056b018d608e9442f21152e223592a231710 ++
      wordBlock 18 46 0x942213a2c489b49530499813a2054001d1009530258d10cc0450011420458d1234449138489a12e684e921616869821aa0892362d64c499b181ec644f195bc9c232a88d08d74636d246f495b04bd81364052a01992076502260089c022f60932425ad0a4602b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible9Modes.m3252.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3252 : BetaIrreducible9Modes.m3252.Ranked models[3]! BetaPrefixes.p331 40 48 :=
  ((((ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible9Rows9
