module

public import Draft.Core.GateProbeNumbers
public import Draft.Core.GateRowsData.cubeScreen

@[expose] public section

/-! # Numbered cycle witnesses for the physical gate screen -/

namespace Seven.GateProbe.cubeProbeWalks

open GateModeBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem block0 : checked 7 (cubeScreen.witnesses.take 16)=true := by decide +kernel

private theorem block1 : checked 7 ((cubeScreen.witnesses.drop 16).take 16)=true := by decide +kernel

private theorem block2 : checked 7 ((cubeScreen.witnesses.drop 32).take 16)=true := by decide +kernel

private theorem block3 : checked 7 ((cubeScreen.witnesses.drop 48).take 16)=true := by decide +kernel

private theorem block4 : checked 7 ((cubeScreen.witnesses.drop 64).take 16)=true := by decide +kernel

private theorem block5 : checked 7 ((cubeScreen.witnesses.drop 80).take 16)=true := by decide +kernel

private theorem block6 : checked 7 ((cubeScreen.witnesses.drop 96).take 16)=true := by decide +kernel

private theorem block7 : checked 7 ((cubeScreen.witnesses.drop 112).take 16)=true := by decide +kernel

theorem tested : checked 7 cubeScreen.witnesses=true :=
  (checked_take_drop 7 16 (xs:=cubeScreen.witnesses) block0 (checked_take_drop 7 16 (xs:=(cubeScreen.witnesses.drop 16)) block1 (checked_take_drop 7 16 (xs:=(cubeScreen.witnesses.drop 32)) block2 (checked_take_drop 7 16 (xs:=(cubeScreen.witnesses.drop 48)) block3 (checked_take_drop 7 16 (xs:=(cubeScreen.witnesses.drop 64)) block4 (checked_take_drop 7 16 (xs:=(cubeScreen.witnesses.drop 80)) block5 (checked_take_drop 7 16 (xs:=(cubeScreen.witnesses.drop 96)) block6 block7)))))))

end Seven.GateProbe.cubeProbeWalks
