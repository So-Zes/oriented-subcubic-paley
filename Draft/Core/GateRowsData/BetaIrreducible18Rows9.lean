module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows9

def input0 : Chunk := ⟨112,
      wordBlock 18 60 0x10bd844c91133445ad1252c495b12648499312d2e10ae8487a122c84a1a12ae84b5a16d686d721c1c870aa1cd5880762035883d62234888da26318a8722a898ab262af18b0762da5900ae4033908da42f6918ca4a3392a264ac992d2f102ec4a1b12aec4d73135ec4d9b16aec5c4b2364c8d9b2631d00af4033d01cf40add1a274712c42bb211d ++
      wordBlock 18 59 0x2208d076481d95076a825050ad702b6412b244d928407610ad8764a2b5c8b33644a991a2646f192d6e4d92c499b1766c644f195bc82372234c89d3235ec94772681cad934113d122744a9d18ab4631d1bc74903d244f491bd252c12d604bd81366056b416d60656c19920664c22f608d9023660932424cd093c424f50969425ad0a56c2da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m3268.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨113,
      wordBlock 18 60 0x12340494b1256c4990126a2102e8487a128084a1212ac852a216d686d721c1c8734a1d94888da22f688e822a1b8a8722c658b696402b900ce42a89122244c8928ce4b4b9334b102ec42b71116c4aa3131ec4d931366c52a316d6c64432300c8c632364c8d9b2918d00af4033d052f4712d2d2c15a80634022f010bc044c8116a21a1c90bc31716 ++
      wordBlock 18 45 0x243900ad904cd2136b613a08807a26368a9922ba48b592402e900db1266c8197208dc83db2234c92372518c98db2766cad934636d2443494bd256c139004e8013a405b58191807650227008bd8236408d9824c8093c029180b6944270116b446ca1232048ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m3268.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨114,
      wordBlock 18 60 0xad842da5109c042f61132444cd1256c499012d2e10ae8487a122e84a12128684bda14a885b5a1cd588076203588bda23a08ad662cad902ae4280912224ac9930b7101ec40bb1284c4c031310c4c631360c5abb201dc80d72260c8d632631c9d272761ca4632958d046f414bd0c034689d1a3b4a8b056a019901152045a8872b22a1992a2f10ae ++
      wordBlock 18 44 0x54004390136b613a08aa322ba48b336408b928c64af1c48bb1260c58bb1636c6d6f2236c92372518c95232900d00db46f1d1c474903d244f4948d252c12f604d80139004e8013a405b58195b0765022f608d6024cd093d425480969426f10a4602b59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m3268.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨115,
      wordBlock 18 60 0x933424f50968425a90a3c029180ad642ba1109c044cd113c0454912340494a125684992126a84daa842ba121e848ba128686b521b5c8734a201d880d620f5888da2260898c62b598b0764a8992b264cadc40bb12aec4c1b131ec4d9316d6c64431918c82b72300c8c632749ca4634689d1c4b47490634022f010bc22a1990bc310aec447b1716 ++
      wordBlock 18 49 0x1266076481daa0ad902ba40b6904300112a6126684e5213ac85aba1ba48764a23a4892b624f58ae922ccd8b6924035900da40ad90aba463691bc64a31932371266c58bb1636c92372518cad934035d023b4631d24034910d252b4b4904b5813a405b581b5c076501dac089c02364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m3268.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨116,
      wordBlock 18 60 0x116b446ca1232848f01256c4993126a84daa84a0212a885b5a1a1b870aa201d880d6226088a0222f68a86e2a898ad662c1d8b6964033902ae428090aa246ca9286f10abc456f1280c4c5b1318c4d8314a8c5b5b1910c64632260c9d272918ca5634033d056f4300d1a274749d2a2f4b4b0634022f008d8042f01152242f092a2f1716c84772360 ++
      wordBlock 18 43 0x31833d20cc1306076481d95076a81dad0940445001364a10ab85bda1d92903da4240913c3102dc499b231ec9223251dc9523462ad244f494b04b4012d604d8014a805b58227008bd824c8093c025480952425610969425ad0a4602da5109c044f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m3268.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨117,
      wordBlock 18 60 0x968425a909bc429180ae8444c911b2846f211d28495b126484b4b840ba121e848ba1280852a21d94888da228088bd226f18a8722a898ad862ba1900ce40ab90a0242a89122246f2928ce4ac9936ab102ec446f1300c4c43135ec4d931366c52a31918c846f2280c8c632366ca563402bd00cf4073d0c034488d1a274749d2a2c4548868724a8b ++
      wordBlock 18 60 0x4c40131805400151805e481d92076a82300094602ba40b69043001244c4d92858da16d28764a1daa88e922acc8ae922c648b5922da492bc64d92c499b16d2c5d9b1913c88d32264c89d32500c95232636c9c072b64d053b4636d19db46a9d1bc74913d252c12f404d78136604e5013ac052a0155806440199207650235808e9024c9093c42548 ++
      wordBlock 18 1 0x4310⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m3268.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨118,
      wordBlock 18 60 0x1152446ca123284993126ac4daa84a02128484aa212ac84b5212f48686e1b5c870aa1cd287652201d880d623a08a86e2af18ad862ba18b0762c658b2b6402b900ce427090a024488918ca4a1b92b264cadc42b7111bc4d731364c52a31712c6d732035c846f2364c9d2740add046f4270d0aa34488d18cb4712d1d2415a80664023a0116a3211d ++
      wordBlock 18 60 0x740b183311476439092e4f162aca2232903d20cf4b0305e481d92094742b5c0ad902ba40b6b4439011d244d9284982139084e821d92892362ba48b5924af1c498316d2c644b1913c646f248dca203291bcad934113d1bc74888d240f4913d252b495a04b5012f404e8013a4052a018d206d70227008bd024c9093c425490ad642da5109c044c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m3268.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨119,
      wordBlock 18 60 0xb6944270116b446ca1232848f012520494b1256c499084a02128484ab212d0852a216d68734a22f688e822a898ad662c65902ae42a89132246ca932b71116c456f1310c4c7b1358c4d8314a8c81d72300c8d632749ca4632958d022f411bd0c034689d1d274a8bd2d2c15a80634022f008d8042f0113204548116a21cac88bc242f092a2f1716 ++
      wordBlock 18 48 0x886964390c55832a8c1334a139084e8216f686e9220ad89bda2a648aa062a8c8ae922c8d9022e40f6c499b1913c6d6f2306c8c7b248dc94632548c95674711d244f4948d252f495b04e4013a004e9013a8052a016d607650227008bd824c80952025590958025a50a4602b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m3268.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3268 : BetaIrreducible18Modes.m3268.Ranked models[3]! BetaPrefixes.p331 40 48 :=
  ((((ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible18Rows9
