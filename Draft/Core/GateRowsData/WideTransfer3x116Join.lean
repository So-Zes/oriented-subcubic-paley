module

public import Draft.Core.GateRowsData.WideTransfer3x116Windows0
public import Draft.Core.GateRowsData.WideTransfer3x116Windows1

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x116

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode1x879.values SignedMode3x116.values locations 0 72=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=24) (m:=48) w0 (ExceptionBlocks.window_join (start:=24) (n:=24) (m:=24) w24 w48))

theorem checked : Transfer.imagesAt transform (alpha1betaModes.m879.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 879).kinds)) beta1betaModes.m116.bad addresses=true := by
  rw [←SignedMode1x879.physical,←SignedMode3x116.physical,←locations_actual]
  apply ExceptionBlocks.images_mapped SignedMode1x879.values SignedMode3x116.values locations (by decide +kernel)
  have equal : image=(fun v => transform (Transfer.reversedWord (stencil GateBits.models[1]! 879).kinds v)) := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x116
