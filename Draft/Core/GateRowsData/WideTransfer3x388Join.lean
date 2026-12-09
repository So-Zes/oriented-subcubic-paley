module

public import Draft.Core.GateRowsData.WideTransfer3x388Windows0
public import Draft.Core.GateRowsData.WideTransfer3x388Windows1

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x388

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode1x1075.values SignedMode3x388.values locations 0 1773=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=877) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) w0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) w128 w256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) w640 w768))) (ExceptionBlocks.window_join (start:=896) (n:=384) (m:=493) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=256) w896 (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) w1024 w1152)) (ExceptionBlocks.window_join (start:=1280) (n:=256) (m:=237) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=109) w1536 w1664))))

theorem checked : Transfer.imagesAt transform (alpha1betaModes.m1075.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1075).kinds)) beta1betaModes.m388.bad addresses=true := by
  rw [←SignedMode1x1075.physical,←SignedMode3x388.physical,←locations_actual]
  apply ExceptionBlocks.images_mapped SignedMode1x1075.values SignedMode3x388.values locations (by decide +kernel)
  have equal : image=(fun v => transform (Transfer.reversedWord (stencil GateBits.models[1]! 1075).kinds v)) := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x388
