module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers185

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5214_addresses : Array Nat := (wordBlock 9 60 0x8fc522d158bc6235198dc321d0d87c46271089422150985c0a070583c120cfa7e3edfafe803fe02f77cbd9f0f0793c5e6f47aba9d6ec773b5dee774ba1c2e371391cce5 ++
      wordBlock 9 60 0x41a150e844322112773c1cce87e3c9d4ec7c3e9fcf67a389c8cc683299cd26a361b8d66d379c0c26331190a4542894caa572b160b25a2e178b65d2f980a04e27c723d1d ++
      wordBlock 9 60 0x66b3d98ce57acd5cb2582d162b55f2d970b75cae978bb5eaad4aa64fa814ea854aa942a2562b546a44a255309b4f27538964ba41229a4ca49268a4622d1a8e47a010481 ++
      wordBlock 9 60 0x181c100c04834140e0583c24140985420160885c301a0c86c381e0e87c40221088dbce06eb7dacda6ab65b0dc6bb6da0d26a345a6c0612fd82c66531592c46430d8ecb ++
      wordBlock 9 48 0x26134944b249208e461f0fc88452010486421e0f4743b1c0e45e2e1a8d06230198c86c37158a84a24160b44e26148a00004008140406).toArray

theorem row5214_length : List.length beta1betaModes.m2596.bad = 288 := by decide +kernel

theorem row5214_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2596).kinds (stencil GateBits.models[3]! 5214).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2596.bad beta1betaModes.m5214.bad row5214_addresses 0 100 = true := by decide +kernel

theorem row5214_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2596).kinds (stencil GateBits.models[3]! 5214).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2596.bad beta1betaModes.m5214.bad row5214_addresses 100 100 = true := by decide +kernel

theorem row5214_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2596).kinds (stencil GateBits.models[3]! 5214).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2596.bad beta1betaModes.m5214.bad row5214_addresses 200 87 = true := by decide +kernel

theorem row5214_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2596).kinds (stencil GateBits.models[3]! 5214).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2596.bad beta1betaModes.m5214.bad row5214_addresses 287 1 = true := by decide +kernel

theorem row5214 : Transfer.Receipt (stencil GateBits.models[3]! 2596) (stencil GateBits.models[3]! 5214)
    beta1betaModes.m2596.bad beta1betaModes.m5214.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row5214_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join row5214_window0 row5214_window1) row5214_window2) row5214_window3)
  rw [row5214_length]
  exact h

def row5220_addresses : Array Nat := (wordBlock 10 60 0xaaeacab6aea9ea1a8aa3a92a5a9a97a629ba7299a6a9da7a9fa8296a4690a4e92a5694a3a8fa1e86a2e8aa2289a368ca0a83a12859f27da06809fe7e9da779e2799ea7b9c2719ca739d275 ++
      wordBlock 10 60 0x4f54b515555596258d46531575613f501495290c4350e43d16461174650a42d1e47d2249123495084251244d2a4b12b4b5104451a46d144552e4bd304c5204852649d1c475284a6a8aa6aa ++
      wordBlock 10 60 0x60d826456d5c16e5bd755d9735d184651955c5725f57e6158e63d7c5ed9364941509384cd325114351d394e93c4ed4d5394f54151549595695b4dd364d1355215454d5e5716057d5d5853e ++
      wordBlock 10 60 0x665b06c5b56ddb46d9b26cdb96e19e6b9af685a065d966759c695a4689a36b5aa6adac67da96a1a7699bb6e97f619875e177605805a56a599656298b6258d6218c6416b5b1795e9645a167 ++
      wordBlock 10 60 0x7de048160c8360e83dbe705c27a1c5719c7721cd739ed75dd8791e372dcc751d174dd26f1bd6fdc079dc3711d5759e077ddd785de789cf7b1d07a5d9769e6795c9729dc76dea7ad9a66d98 ++
      wordBlock 10 60 0x8ba2d8be1a882218c2318da378521586e1c89a27892258ca338d2358a229876388e62a8adee7bdf07c61084a1184e00805f47e1f97f9ff80a0381a077c9f37d5f67e9fb7f1fd82a0b82209 ++
      wordBlock 10 60 0x99e689a66a9ae6c9b66e9be589665a96e5c9765f97a609866398a559525795a5394a4b92a489264c9364f93a50946459124791a419024390a3f8fa3d8f23b8ea2288e1685e188661e87e2c ++
      wordBlock 10 60 0x1302c0b41f0781d07013048150502b0a8300c42f0cc2e0c8170582108823080290a0190681b060370d82609c340d425090010000f03807018050100d0300902003008110400b02a6499666 ++
      wordBlock 10 60 0x1b863188741d4731dc721d883208852107b1e8791e0711c0802046a1ac3b0e8390e05115453148501503d0f03f0f84611c441145b16857158491204b1284110c401084f1385d170591604d ++
      wordBlock 10 60 0x324a72989a26c9d2708b2288d230ab2a4ad2a8a82b08f2389224ca02849e27c902449726099258a529095250af2b8a32887c1f4641947f1f86619c681a46c1b4611785f18087224862206f ++
      wordBlock 10 60 0x40d00404ee3bcf43d5044150641cf83e4e83a4f03c4b22ccb92e8b82ecc4314ce33cc230cb42d4b62dcbf2f8ca330cb334b12c0d4354d134cd0348d8364c1300db368c631cd635cbd2f0c8 ++
      wordBlock 10 27 0xea3acdc374e6390e539cec3b4f23cce0384e238cf63dcfa3f0fb3f4de37cfe408ff).toArray

theorem row5220_length : List.length beta1betaModes.m2602.bad = 687 := by decide +kernel

theorem row5220_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2602).kinds (stencil GateBits.models[3]! 5220).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2602.bad beta1betaModes.m5220.bad row5220_addresses 0 100 = true := by decide +kernel

theorem row5220_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2602).kinds (stencil GateBits.models[3]! 5220).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2602.bad beta1betaModes.m5220.bad row5220_addresses 100 100 = true := by decide +kernel

theorem row5220_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2602).kinds (stencil GateBits.models[3]! 5220).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2602.bad beta1betaModes.m5220.bad row5220_addresses 200 87 = true := by decide +kernel

theorem row5220_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2602).kinds (stencil GateBits.models[3]! 5220).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2602.bad beta1betaModes.m5220.bad row5220_addresses 287 70 = true := by decide +kernel

theorem row5220_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2602).kinds (stencil GateBits.models[3]! 5220).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2602.bad beta1betaModes.m5220.bad row5220_addresses 357 59 = true := by decide +kernel

theorem row5220_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2602).kinds (stencil GateBits.models[3]! 5220).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2602.bad beta1betaModes.m5220.bad row5220_addresses 416 53 = true := by decide +kernel

theorem row5220_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2602).kinds (stencil GateBits.models[3]! 5220).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2602.bad beta1betaModes.m5220.bad row5220_addresses 469 48 = true := by decide +kernel

theorem row5220_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2602).kinds (stencil GateBits.models[3]! 5220).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2602.bad beta1betaModes.m5220.bad row5220_addresses 517 44 = true := by decide +kernel

theorem row5220_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2602).kinds (stencil GateBits.models[3]! 5220).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2602.bad beta1betaModes.m5220.bad row5220_addresses 561 41 = true := by decide +kernel

theorem row5220_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2602).kinds (stencil GateBits.models[3]! 5220).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2602.bad beta1betaModes.m5220.bad row5220_addresses 602 39 = true := by decide +kernel

theorem row5220_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2602).kinds (stencil GateBits.models[3]! 5220).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2602.bad beta1betaModes.m5220.bad row5220_addresses 641 36 = true := by decide +kernel

theorem row5220_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2602).kinds (stencil GateBits.models[3]! 5220).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2602.bad beta1betaModes.m5220.bad row5220_addresses 677 10 = true := by decide +kernel

theorem row5220 : Transfer.Receipt (stencil GateBits.models[3]! 2602) (stencil GateBits.models[3]! 5220)
    beta1betaModes.m2602.bad beta1betaModes.m5220.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row5220_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5220_window0 row5220_window1) row5220_window2) row5220_window3) row5220_window4) row5220_window5) row5220_window6) row5220_window7) row5220_window8) row5220_window9) row5220_window10) row5220_window11)
  rw [row5220_length]
  exact h

def row5238_addresses : Array Nat := (wordBlock 8 60 0xa1a0aeaf99989b9a9796a5a49d9ca6a793929e9fa8a99594a2a3aaab8d8c8e87869091888b898a8f857b7a7c808184828379787d7e7f757473727776 ++
      wordBlock 8 60 0xdef1f2f3f4e3e4f5f6e5e6f7f8e9eac3c4cdcecbcccfd0d5d6bdbec5c6c7c8d1d2bfc0c1c2c9cad3d4d7d8d9dabcb0b1b2b4b6b5b7b8b9babbb3acad ++
      wordBlock 8 60 0x341f1e28292d2c212022232f2e2b2a11100a0b19181b1a1d1c0c0d131215140e0f060708091716030201000504dbdcebecedeeeff0e7e8e1e2dfe0dd ++
      wordBlock 8 60 0x6f707160615e5f64655c5d5a5b626358594647515049484b4a52534d4c4445545543424f4e565739383c3d3e3f40413b3a3637313024253332262735 ++
      wordBlock 8 9 0x6a6b6c6d666768696e).toArray

theorem row5238_length : List.length beta1betaModes.m2594.bad = 249 := by decide +kernel

theorem row5238_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2594).kinds (stencil GateBits.models[3]! 5238).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2594.bad beta1betaModes.m5238.bad row5238_addresses 0 100 = true := by decide +kernel

theorem row5238_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2594).kinds (stencil GateBits.models[3]! 5238).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2594.bad beta1betaModes.m5238.bad row5238_addresses 100 100 = true := by decide +kernel

theorem row5238_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2594).kinds (stencil GateBits.models[3]! 5238).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2594.bad beta1betaModes.m5238.bad row5238_addresses 200 49 = true := by decide +kernel

theorem row5238 : Transfer.Receipt (stencil GateBits.models[3]! 2594) (stencil GateBits.models[3]! 5238)
    beta1betaModes.m2594.bad beta1betaModes.m5238.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row5238_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row5238_window0 row5238_window1) row5238_window2)
  rw [row5238_length]
  exact h

end Seven.GateSheet.beta1betaTransfers185
