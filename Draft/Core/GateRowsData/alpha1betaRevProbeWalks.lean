module

public import Draft.Core.GateProbeNumbers
public import Draft.Core.GateRowsData.alpha1betaRevScreen

@[expose] public section

/-! # Numbered cycle witnesses for the physical gate screen -/

namespace Seven.GateProbe.alpha1betaRevProbeWalks

open GateModeBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem block0 : checked 10 (alpha1betaRevScreen.witnesses.take 16)=true := by decide +kernel

private theorem block1 : checked 10 ((alpha1betaRevScreen.witnesses.drop 16).take 16)=true := by decide +kernel

private theorem block2 : checked 10 ((alpha1betaRevScreen.witnesses.drop 32).take 16)=true := by decide +kernel

private theorem block3 : checked 10 ((alpha1betaRevScreen.witnesses.drop 48).take 16)=true := by decide +kernel

private theorem block4 : checked 10 ((alpha1betaRevScreen.witnesses.drop 64).take 16)=true := by decide +kernel

private theorem block5 : checked 10 ((alpha1betaRevScreen.witnesses.drop 80).take 16)=true := by decide +kernel

private theorem block6 : checked 10 ((alpha1betaRevScreen.witnesses.drop 96).take 16)=true := by decide +kernel

theorem tested : checked 10 alpha1betaRevScreen.witnesses=true :=
  (checked_take_drop 10 16 (xs:=alpha1betaRevScreen.witnesses) block0 (checked_take_drop 10 16 (xs:=(alpha1betaRevScreen.witnesses.drop 16)) block1 (checked_take_drop 10 16 (xs:=(alpha1betaRevScreen.witnesses.drop 32)) block2 (checked_take_drop 10 16 (xs:=(alpha1betaRevScreen.witnesses.drop 48)) block3 (checked_take_drop 10 16 (xs:=(alpha1betaRevScreen.witnesses.drop 64)) block4 (checked_take_drop 10 16 (xs:=(alpha1betaRevScreen.witnesses.drop 80)) block5 block6))))))

end Seven.GateProbe.alpha1betaRevProbeWalks
