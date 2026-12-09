module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers36

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row582_addresses : Array Nat := (wordBlock 9 60 0x86435eaf68b45d70c4bcc824355ab4924b5daf5f198cd8743eb35ab2d9abf608f47d734b5f4fa7f2693d02832894d398b695fdb645239a4d66d37954ad94cb79bd1bade ++
      wordBlock 9 60 0x83d6eb8c864bf9ff53aa42a16d56b5eaf6eb7650a86f17940e09389cc4a26b4603b5dd0884ae9aed8884459ccf8c4666131a351e89458a455bee08e476793db8dcadd6f ++
      wordBlock 9 60 0xb0b95c6e45bad56d4aa4526c962b1b65b4f77c4ea76f97d5329b0080cca66db6e3a1d32c96c6a3702a7bf5f6fc61b058552a8546f176bbbbde0d068d5eb0e673d9ed106 ++
      wordBlock 9 60 0x40a95485d2e18cc4753b0f87e6d370c464ab552a550af57211068642acd645f2f27d3c7c3d9309665322210ec663baae0d46934d7abb5e5b2d56bbadcee8e1714ba5f05 ++
      wordBlock 9 60 0x141c4e47d3f00044892411c8ca7530b45c1c0dac56006038d86e542aa81421d1a998923a1d9a8d27a3ca713a0f080bc60944aa35189148160b21109140a23c1ea8d4482 ++
      wordBlock 9 60 0xb9c0de41201d0e6150b168b608048ac586030a49262a14a00fe030206434964bab15a0505134940b0611488994c0d0669b4d0341c1e0f9389e673410886773c0804227 ++
      wordBlock 9 21 0x261294ca4140995cac23122291601010e0726b362391e18).toArray

theorem row582_length : List.length (alpha1betaModes.m1351.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1351).kinds)) = 381 := by decide +kernel

theorem row582_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1351).kinds (stencil GateBits.models[3]! 582).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1351.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1351).kinds)) beta1betaModes.m582.bad row582_addresses 0 100 = true := by decide +kernel

theorem row582_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1351).kinds (stencil GateBits.models[3]! 582).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1351.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1351).kinds)) beta1betaModes.m582.bad row582_addresses 100 100 = true := by decide +kernel

theorem row582_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1351).kinds (stencil GateBits.models[3]! 582).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1351.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1351).kinds)) beta1betaModes.m582.bad row582_addresses 200 87 = true := by decide +kernel

theorem row582_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1351).kinds (stencil GateBits.models[3]! 582).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1351.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1351).kinds)) beta1betaModes.m582.bad row582_addresses 287 70 = true := by decide +kernel

theorem row582_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1351).kinds (stencil GateBits.models[3]! 582).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1351.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1351).kinds)) beta1betaModes.m582.bad row582_addresses 357 24 = true := by decide +kernel

theorem row582 : Transfer.Receipt (stencil GateBits.models[10]! 1351) (stencil GateBits.models[3]! 582)
    (alpha1betaModes.m1351.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1351).kinds)) beta1betaModes.m582.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩,row582_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row582_window0 row582_window1) row582_window2) row582_window3) row582_window4)
  rw [row582_length]
  exact h

def row586_addresses : Array Nat := (wordBlock 8 60 0xbabb9091cccd9899abaaadacafae80819495c6c7a2a3d8d98584898887868a8be2e3a0a1b0b1dadb8e8fa4a5cecfb2b3dedf9293d0d1a6a7d6d7b6b7 ++
      wordBlock 8 60 0xe0f30311c1d9697c8c9b4b57475dcddcbca7a7bbcbda8a97677d4d5bfbe9b9a7c7d8283c2c3b8b9d2d39d9c9f9e7e7fc0c18c8d7273e0e1c5c47879 ++
      wordBlock 8 60 0x21204b4a47465253232229284d4c07065d5c25246d6c2b2a55540b0a171663622d2c3b3a59581f1e4948373657563f3e0c0d18191a1b26272e2f3233 ++
      wordBlock 8 48 0x6667353443425b5a01006f6e39385f5e454469680504111071703d3c4f4e0302505115144140656409086b6a13126160).toArray

theorem row586_length : List.length (alpha1betaModes.m1301.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1301).kinds)) = 228 := by decide +kernel

theorem row586_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1301).kinds (stencil GateBits.models[3]! 586).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1301.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1301).kinds)) beta1betaModes.m586.bad row586_addresses 0 100 = true := by decide +kernel

theorem row586_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1301).kinds (stencil GateBits.models[3]! 586).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1301.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1301).kinds)) beta1betaModes.m586.bad row586_addresses 100 100 = true := by decide +kernel

theorem row586_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1301).kinds (stencil GateBits.models[3]! 586).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1301.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1301).kinds)) beta1betaModes.m586.bad row586_addresses 200 28 = true := by decide +kernel

theorem row586 : Transfer.Receipt (stencil GateBits.models[10]! 1301) (stencil GateBits.models[3]! 586)
    (alpha1betaModes.m1301.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1301).kinds)) beta1betaModes.m586.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩,row586_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row586_window0 row586_window1) row586_window2)
  rw [row586_length]
  exact h

end Seven.GateSheet.beta1betaTransfers36
