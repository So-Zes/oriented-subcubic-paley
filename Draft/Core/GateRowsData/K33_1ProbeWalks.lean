module

public import Draft.Core.GateProbeNumbers
public import Draft.Core.GateRowsData.K33_1Screen

@[expose] public section

/-! # Numbered cycle witnesses for the physical gate screen -/

namespace Seven.GateProbe.K33_1ProbeWalks

open GateModeBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem block0 : checked 9 (K33_1Screen.witnesses.take 16)=true := by decide +kernel

private theorem block1 : checked 9 ((K33_1Screen.witnesses.drop 16).take 16)=true := by decide +kernel

private theorem block2 : checked 9 ((K33_1Screen.witnesses.drop 32).take 16)=true := by decide +kernel

private theorem block3 : checked 9 ((K33_1Screen.witnesses.drop 48).take 16)=true := by decide +kernel

private theorem block4 : checked 9 ((K33_1Screen.witnesses.drop 64).take 16)=true := by decide +kernel

private theorem block5 : checked 9 ((K33_1Screen.witnesses.drop 80).take 16)=true := by decide +kernel

private theorem block6 : checked 9 ((K33_1Screen.witnesses.drop 96).take 16)=true := by decide +kernel

private theorem block7 : checked 9 ((K33_1Screen.witnesses.drop 112).take 16)=true := by decide +kernel

private theorem block8 : checked 9 ((K33_1Screen.witnesses.drop 128).take 16)=true := by decide +kernel

private theorem block9 : checked 9 ((K33_1Screen.witnesses.drop 144).take 16)=true := by decide +kernel

private theorem block10 : checked 9 ((K33_1Screen.witnesses.drop 160).take 16)=true := by decide +kernel

private theorem block11 : checked 9 ((K33_1Screen.witnesses.drop 176).take 16)=true := by decide +kernel

private theorem block12 : checked 9 ((K33_1Screen.witnesses.drop 192).take 16)=true := by decide +kernel

private theorem block13 : checked 9 ((K33_1Screen.witnesses.drop 208).take 16)=true := by decide +kernel

private theorem block14 : checked 9 ((K33_1Screen.witnesses.drop 224).take 16)=true := by decide +kernel

private theorem block15 : checked 9 ((K33_1Screen.witnesses.drop 240).take 16)=true := by decide +kernel

private theorem block16 : checked 9 ((K33_1Screen.witnesses.drop 256).take 16)=true := by decide +kernel

private theorem block17 : checked 9 ((K33_1Screen.witnesses.drop 272).take 16)=true := by decide +kernel

private theorem block18 : checked 9 ((K33_1Screen.witnesses.drop 288).take 16)=true := by decide +kernel

theorem tested : checked 9 K33_1Screen.witnesses=true :=
  (checked_take_drop 9 16 (xs:=K33_1Screen.witnesses) block0 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 16)) block1 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 32)) block2 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 48)) block3 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 64)) block4 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 80)) block5 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 96)) block6 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 112)) block7 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 128)) block8 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 144)) block9 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 160)) block10 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 176)) block11 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 192)) block12 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 208)) block13 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 224)) block14 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 240)) block15 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 256)) block16 (checked_take_drop 9 16 (xs:=(K33_1Screen.witnesses.drop 272)) block17 block18))))))))))))))))))

end Seven.GateProbe.K33_1ProbeWalks
