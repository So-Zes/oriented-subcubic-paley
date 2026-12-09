module

public import Draft.Core.GateProbeNumbers
public import Draft.Core.GateRowsData.gamma0betaScreen

@[expose] public section

/-! # Numbered cycle witnesses for the physical gate screen -/

namespace Seven.GateProbe.gamma0betaProbeWalks

open GateModeBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem block0 : checked 2 (gamma0betaScreen.witnesses.take 16)=true := by decide +kernel

private theorem block1 : checked 2 ((gamma0betaScreen.witnesses.drop 16).take 16)=true := by decide +kernel

private theorem block2 : checked 2 ((gamma0betaScreen.witnesses.drop 32).take 16)=true := by decide +kernel

private theorem block3 : checked 2 ((gamma0betaScreen.witnesses.drop 48).take 16)=true := by decide +kernel

private theorem block4 : checked 2 ((gamma0betaScreen.witnesses.drop 64).take 16)=true := by decide +kernel

private theorem block5 : checked 2 ((gamma0betaScreen.witnesses.drop 80).take 16)=true := by decide +kernel

private theorem block6 : checked 2 ((gamma0betaScreen.witnesses.drop 96).take 16)=true := by decide +kernel

theorem tested : checked 2 gamma0betaScreen.witnesses=true :=
  (checked_take_drop 2 16 (xs:=gamma0betaScreen.witnesses) block0 (checked_take_drop 2 16 (xs:=(gamma0betaScreen.witnesses.drop 16)) block1 (checked_take_drop 2 16 (xs:=(gamma0betaScreen.witnesses.drop 32)) block2 (checked_take_drop 2 16 (xs:=(gamma0betaScreen.witnesses.drop 48)) block3 (checked_take_drop 2 16 (xs:=(gamma0betaScreen.witnesses.drop 64)) block4 (checked_take_drop 2 16 (xs:=(gamma0betaScreen.witnesses.drop 80)) block5 block6))))))

end Seven.GateProbe.gamma0betaProbeWalks
