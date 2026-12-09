module

public import Draft.Core.GateRowsData.WideTransfer3x2730Windows0
public import Draft.Core.GateRowsData.WideTransfer3x2730Windows1

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x2730

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x1544.values SignedMode3x2730.values locations 0 75=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=48) (m:=27) (ExceptionBlocks.window_join (start:=0) (n:=24) (m:=24) w0 w24) (ExceptionBlocks.window_join (start:=48) (n:=24) (m:=3) w48 w72))

theorem checked : Transfer.imagesAt transform beta1betaModes.m1544.bad beta1betaModes.m2730.bad addresses=true := by
  rw [←SignedMode3x1544.physical,←SignedMode3x2730.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x1544.values SignedMode3x2730.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x2730
