module

public import Draft.Core.GateProbeNumbers
public import Draft.Core.GateRowsData.doubleK4Screen

@[expose] public section

/-! # Numbered cycle witnesses for the physical gate screen -/

namespace Seven.GateProbe.doubleK4ProbeWalks

open GateModeBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem block0 : checked 6 (doubleK4Screen.witnesses.take 16)=true := by decide +kernel

private theorem block1 : checked 6 ((doubleK4Screen.witnesses.drop 16).take 16)=true := by decide +kernel

private theorem block2 : checked 6 ((doubleK4Screen.witnesses.drop 32).take 16)=true := by decide +kernel

private theorem block3 : checked 6 ((doubleK4Screen.witnesses.drop 48).take 16)=true := by decide +kernel

private theorem block4 : checked 6 ((doubleK4Screen.witnesses.drop 64).take 16)=true := by decide +kernel

private theorem block5 : checked 6 ((doubleK4Screen.witnesses.drop 80).take 16)=true := by decide +kernel

theorem tested : checked 6 doubleK4Screen.witnesses=true :=
  (checked_take_drop 6 16 (xs:=doubleK4Screen.witnesses) block0 (checked_take_drop 6 16 (xs:=(doubleK4Screen.witnesses.drop 16)) block1 (checked_take_drop 6 16 (xs:=(doubleK4Screen.witnesses.drop 32)) block2 (checked_take_drop 6 16 (xs:=(doubleK4Screen.witnesses.drop 48)) block3 (checked_take_drop 6 16 (xs:=(doubleK4Screen.witnesses.drop 64)) block4 block5)))))

end Seven.GateProbe.doubleK4ProbeWalks
