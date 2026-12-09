module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible16Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible16Rows2

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0x81ed1202244c4c98da51bda9205264a5ed4c02b64d6f6b081644b2406549d101a46f4adeb642a0058d8b891b1b374898d93a4a84052b6b0b56b23076615ac6b5cc93a64774908da1404a1b951332b683b54c9b9a59a273891236260090b522025496cecde4a40dc880b5936c6f656ed64 ++
      wordBlock 15 59 0xda39bcada63b635b4576b1a01e405680d51232b4c648cc9d1a42b488803d00ae01ac48589531b469235260a4e9640ec88591ac90b9223254e903d221a46b5aceb63206c446c8d6990033247648ed21dad40ec856d120226444eca9915adb2766500ce91a4034ad6b5af649ed6c0ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible16Modes.m1624.check models[1]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 60 0xa6015b4ab7b5712b081634ac805912c90192272806549d101a46f4adea89d693ad6ca1695002c6c5c48bc91ba45080b0b56323076615ae649d323a8977490a0250dca89a2375326e325cd2ba258d93344e712ce9248d898013a4485a91012a4b6766f25206e44048d2b5936c6f656ed64 ++
      wordBlock 15 60 0xce9c48d1214b79190356b336b1103532348079015a0355698ad655b1b2746910d2a600f402b890b12a636746f2a4c149d2c81d91ac90b92a7481e910d234446c8d6991b3b2476b503b215b44ec8d915adb24064c8ca019d234406900d2b5ad6bc647b5b02b607b44c98ded490293b52f6 ++
      wordBlock 15 2 0x2a646360⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible16Modes.m1630.check models[1]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 15 60 0xa4c949da97b5300ad935b4ab7b5712b081644ac8de4adca93a2034806912d237a56f58deb642b5a58d8b89179236366e913a4a84052b6b0b56323076615ae649d323a8977492a2687b5440a9937192e695d12c2b78d93344e712ce9248d898013a4485a9101b3b481b9101234ad8decad ++
      wordBlock 15 59 0xe216a81e303403c80ad01aa27456b2c91993034a9803d00ae01ac48889531bca93a56d1b20764432446910d235ad335ac9036223646b4cc91d923b4876b503b215b4480899113b2b4956b6c9d994033a46900d2b5ad6bd927b48f6b600dc0ad81ed10b6244c4c98d131b4a37b5240⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible16Modes.m1632.check models[1]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 15 60 0xa5ed4c02b6956f6b081644ac8de480c95b95274406900d225a46f4ad95002c6c5c48bc91a1b363698d9420295b585ab19183b30ad7324e991d44bba48501286e544cc2d99a541daa64dc64b9a5744b1b26689ce259d2491b13a4485a91012a4b6766f25206e44048d2b5936c6f656ed64 ++
      wordBlock 15 60 0xb599b589015a0355698ad8d93a34856910f65600f402b806b12163675246a4c15b3ac8d6485c953a40f4886b63206c446c8d6990033247648ed21dad40ec856d120227646c8a9915a4b2766500ce91a4034ad6b5af649ed23dad815b03da216c48089131a26364c6d28ded49029325276 ++
      wordBlock 15 1 0x3791⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible16Modes.m1648.check models[1]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 15 60 0x5692c9d99d234806b5af6b6056c0f6895b1326364c6d28ded4bda98056f6b225646f256e549d201a56f5ad95002c6c5e48d8d9ba44cec9d254202c2d5ac8c1d98d6ba8977490a02564ccd2a1ed446ee325d12c15b856f3896749246c4c009d2242d48809525b3b481b9101234ad8decad ++
      wordBlock 15 58 0x1c44399577455182a675cd1c6218d8f3a636a96f2ade8ad3a5aceb5a3b46b6a66d63406aad315acab63648cc98193a34856910d2a600f402b806b1b3a368c6f2a48d498293a5903b221646b242e488c953a40f488691a223646b4c8d99923b247690ed6a02d40ec856d13b2364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible16Modes.m1650.check models[1]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span1624 : AlphaIrreducible16Modes.m1624.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input0 (by decide +kernel) h0)

theorem span1630 : AlphaIrreducible16Modes.m1630.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input1 (by decide +kernel) h1)

theorem span1632 : AlphaIrreducible16Modes.m1632.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input2 (by decide +kernel) h2)

theorem span1648 : AlphaIrreducible16Modes.m1648.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input3 (by decide +kernel) h3)

theorem span1650 : AlphaIrreducible16Modes.m1650.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input4 (by decide +kernel) h4)


end Seven.GateBits.AlphaIrreducible16Rows2
