module

public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible25Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible25Rows57

def input0 : Chunk := ⟨344,
      wordBlock 18 55 0x13dac2dea8d794368c4eacc4dd893daa573516d4a5b57330a9d4bd35303d8237615cd8d73674c350d4d48539b38ea1e558d55cd55a07b3303ccd8f5035d43d7608ed9a18b42d2d400bba435400d63635e48e5013a8653c2d59d2569585a56f3280ccc033360d4a1b5300d846f62802d0a4b5012ee853d62cc2bb5711⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible25Modes.m922.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨345,
      wordBlock 18 55 0x360ce36e4ce41d5b0696d5cd444f52f4d4c0f615ad8573674c350d4e6ce4e0ad39034f0ad5d1557657302bccc0f5115d5c57631ed9b3b67062d0b4b5052ee90d500358c8d79239400ea1b3ac6d38404f5915632559d95840561096749ccc033364d4c035712d8c00b5a92ee84d7914e1093c2a4f189695accc18bba3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible25Modes.m922.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨346,
      wordBlock 18 55 0xb4a935204db114f6893daa5664d6d4c5b5733246cc99b36a9d41cf5274d8913635c2d6acd6353a8793d6357655695ecc58f3303ccd8f5115d5c57614ed8918d500358c8d63635e48e500394053c64558c956365a06d6843cca033364d4a03668935404d7113a8713c2a5610d681a2ee8d384359d3b30abd857b674e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible25Modes.m922.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨347,
      wordBlock 18 59 0xdb915b0716d4c5b573302ecc99b3761d40cf5073d48d35274d5bc7608dd8573635cd9a33668d2d0acbb6335214ea1e4e0ad3c2b559d5584557655681e5a57b3163d41d7614ed891b635e2d6a0b5ad2ee90d63635e4938404f195584059d25681b5a101695bcc2b73280cca135280d8a00b5a92ee84d7913a8713d625610d674a5a56b3366⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible25Modes.m922.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨348,
      wordBlock 18 55 0xb4813aa30eb1a4f6a956d15664d5d945a1156c1dcc2a75033d444f5274d5b47611ad9a3367022ec0cd48539b38ea1e4e0ad5cd5574555d9559b39681eccc0f5035d43d75305d807b608ed9a18b42d2d414b5a82ee90d632358d8ea193a86ceb1b4e1013c644f19558405a06d6840cc2b75280d846cd6314f0a8bba3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible25Modes.m922.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨349,
      wordBlock 18 54 0x368cd56745b5316d5ccdabb5274d5b47615cd8913668dd9b2b674c2d0acd43535214eb1e4e0ad3d63573575035d43d75285d853b67062d0b4b50039400ea194e1013c2d559c9567656101681b5a10168435a56f30adccd935300d4c1b5712d5c5b615bd9a24b429358c53c62cc2bb33664e10d674ed847b6286⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible25Modes.m922.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

theorem span922 : BetaIrreducible25Modes.m922.Ranked models[3]! BetaPrefixes.p331 130 136 :=
  (((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5))))


end Seven.GateBits.BetaIrreducible25Rows57
