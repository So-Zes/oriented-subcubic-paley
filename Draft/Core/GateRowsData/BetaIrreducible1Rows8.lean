module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible1Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible1Rows8

def input0 : Chunk := ⟨15,
      wordBlock 18 60 0x5891166ca5a06d69025a4696c2d5b191b0766c2b5b1ad6d205b4a96e101b8806e409b9826e649ba896ed85d03374911d84076201d99276a25dd9478275e0ad78675e1ad79235e8407a669ea5c7ad32b06eac1dab0f6ac91ab266ad102b481ad2a6b4c1ad402bce2af44ad033b41dad11bb44ced244b5206dd12b846ee440b9216e48db9b2ae902 ++
      wordBlock 18 60 0x6d505b585ad616d05eb595ae12b4db593c254f3493cea55b595a1b56d7168c25b0556c255b1b16dad6d6b5bda574e11d8507654dda1b76c6ddb5c76d8ddb8c76e71e5ad7ad2deb5badc4abda5b5b5ad712b9636e5adb9c2ae712ba402eceabb6b532664d8d936764ed853c2d4f1913da2549115274558d956d155bc557495604d5903571515d54 ++
      wordBlock 18 1 0x13ae1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible1Modes.m3249.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 18 60 0x17650624419214648d1963465ad1a308695b1a608699a8c0ba32268ca0232c68cb9a3aa18ed863cd294912528094bda56d19686e5a8997652601d98a02648d99b2a6a899ad326b5c9b0b66cad9b34ab02eac1bab076ac3bab0f6ac99ab440ad206bc64af38ad033b446ed244b5102d4c1b7152dc64b734add94b8076e48db9b2ae902bb192ecd2 ++
      wordBlock 18 47 0x5b9caf09435850eb846b9c1ae923c258f69652c696d725d64980b660ad9ad2e6b5baf696d01bb5b5ad840b9036e8c2bb0b6eceabb6b432660cb9832f60d30434e90d50439020e60839920ed84524414bd8534414dd053841532456d115bc459031644c59431654c595b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible1Modes.m3249.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨21,
      wordBlock 18 60 0x6e649bb61740cdd244749d1d91377651e01d782b5e1ad79235e8407a409e9827a649eb4cac1bab076ac3bab0f6ac99ab440ad206b4a9ad306b4c9ad402b902b41dad11bb44ced244b49d2d4c1b5326d500b640edd94b846ee440b9216e6cacc0bb3280ccd933b61d446f515bd45cf5244d4a035344d5a2760add846f6280d8d936485d9b2b6902 ++
      wordBlock 18 51 0x1e943ad61752c66c0d9bc646f695d9437654dd95b76e71dc5477191dda47a56dec647b696b6d6adc4abda5b406ed6d6b5c4ae508b9616e58db96b6eceabb696edadcc89b32e6ccbdb36f6cddc73aa1ced2752f6d5b5b5953d656f5a89d6d2f602ddaa276b4b6c1d9b1ad6c999b4816d2a5b840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible1Modes.m3249.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨22,
      wordBlock 18 60 0x1650c5953166485d9418910636419214648d19324658d196b466ca1a40869921ad72302e8c89a32368c99a32808cb1a32e68ea863ac98eb863ce28f3aa50339491252f695bc65a1b96a265d9498076648d99b2a6a899ab266c2d9b2b66cd2cc91b3266cd2073712cdd273902ced87511bd456f5244d4c035364d5c4b5913d8d936485da40b691a ++
      wordBlock 18 55 0x65081b3ab360ecd858350014b185500194006d958dbda3ba494e125b5c96e925d54980b6609d982b66a0b9ad6e6b8c9ae733226cd5073636cdac73771d58db5676d5b5b5953d656f602dda463695bdad2c32460c99832e60cbd834c10d3a435410d6b439820ed843daa1491052f614dd053841520454c91640c5913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible1Modes.m3249.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨24,
      wordBlock 18 60 0x3686cdb1b37650e42d39234e58d396b4e6ca39e28e9023a468ea1b3ad30eb9c3ae91302e4c99936764dd2538404ed853c64540cd5244558d9567655b45574955dc558135640d59435656d5c5457651624459b2969025ad7330adcc91b3266cd20734a9cdc4b3b61d446f5133d456f5244d4c035481d5a275712d82b7611bd856f6485d92376b4c ++
      wordBlock 18 51 0x3505e36a675656d84acb6f62eb84bc2d2f694bdad36a24ea893ad2cec2d3b694edad4c1d939924f695634459e2968c25a50d69825a6696dadcc8db32f6cd20334a8cd5073676cdac736f6cea875676d5b5b5732d80b76500dad2cb4812d2a4b6362dc48b7922ed84bda2358d8d71235e48d913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible1Modes.m3249.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span3249 : BetaIrreducible1Modes.m3249.Ranked models[3]! BetaPrefixes.p33 7 12 :=
  (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4))))


end Seven.GateBits.BetaIrreducible1Rows8
