module

public import Draft.Core.GateProbeNumbers
public import Draft.Core.GateRowsData.prism1RevScreen

@[expose] public section

/-! # Numbered cycle witnesses for the physical gate screen -/

namespace Seven.GateProbe.prism1RevProbeWalks

open GateModeBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem block0 : checked 11 (prism1RevScreen.witnesses.take 16)=true := by decide +kernel

private theorem block1 : checked 11 ((prism1RevScreen.witnesses.drop 16).take 16)=true := by decide +kernel

private theorem block2 : checked 11 ((prism1RevScreen.witnesses.drop 32).take 16)=true := by decide +kernel

private theorem block3 : checked 11 ((prism1RevScreen.witnesses.drop 48).take 16)=true := by decide +kernel

private theorem block4 : checked 11 ((prism1RevScreen.witnesses.drop 64).take 16)=true := by decide +kernel

private theorem block5 : checked 11 ((prism1RevScreen.witnesses.drop 80).take 16)=true := by decide +kernel

private theorem block6 : checked 11 ((prism1RevScreen.witnesses.drop 96).take 16)=true := by decide +kernel

private theorem block7 : checked 11 ((prism1RevScreen.witnesses.drop 112).take 16)=true := by decide +kernel

private theorem block8 : checked 11 ((prism1RevScreen.witnesses.drop 128).take 16)=true := by decide +kernel

private theorem block9 : checked 11 ((prism1RevScreen.witnesses.drop 144).take 16)=true := by decide +kernel

private theorem block10 : checked 11 ((prism1RevScreen.witnesses.drop 160).take 16)=true := by decide +kernel

theorem tested : checked 11 prism1RevScreen.witnesses=true :=
  (checked_take_drop 11 16 (xs:=prism1RevScreen.witnesses) block0 (checked_take_drop 11 16 (xs:=(prism1RevScreen.witnesses.drop 16)) block1 (checked_take_drop 11 16 (xs:=(prism1RevScreen.witnesses.drop 32)) block2 (checked_take_drop 11 16 (xs:=(prism1RevScreen.witnesses.drop 48)) block3 (checked_take_drop 11 16 (xs:=(prism1RevScreen.witnesses.drop 64)) block4 (checked_take_drop 11 16 (xs:=(prism1RevScreen.witnesses.drop 80)) block5 (checked_take_drop 11 16 (xs:=(prism1RevScreen.witnesses.drop 96)) block6 (checked_take_drop 11 16 (xs:=(prism1RevScreen.witnesses.drop 112)) block7 (checked_take_drop 11 16 (xs:=(prism1RevScreen.witnesses.drop 128)) block8 (checked_take_drop 11 16 (xs:=(prism1RevScreen.witnesses.drop 144)) block9 block10))))))))))

end Seven.GateProbe.prism1RevProbeWalks
