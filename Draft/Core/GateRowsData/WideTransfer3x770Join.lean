module

public import Draft.Core.GateRowsData.WideTransfer3x770Windows0
public import Draft.Core.GateRowsData.WideTransfer3x770Windows1

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x770

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode1x373.values SignedMode3x770.values locations 0 78=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=48) (m:=30) (ExceptionBlocks.window_join (start:=0) (n:=24) (m:=24) w0 w24) (ExceptionBlocks.window_join (start:=48) (n:=24) (m:=6) w48 w72))

theorem checked : Transfer.imagesAt transform alpha1betaModes.m373.bad beta1betaModes.m770.bad addresses=true := by
  rw [←SignedMode1x373.physical,←SignedMode3x770.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode1x373.values SignedMode3x770.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x770
