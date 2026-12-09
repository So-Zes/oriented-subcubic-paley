module

public import Draft.Core.GateRowsData.WideTransfer3x3204Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3204Windows1

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3204

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x1072.values SignedMode3x3204.values locations 0 1659=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=768) (m:=891) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) w0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) w128 w256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=256) w384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640))) (ExceptionBlocks.window_join (start:=768) (n:=384) (m:=507) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) w768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) w896 w1024)) (ExceptionBlocks.window_join (start:=1152) (n:=256) (m:=251) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=123) w1408 w1536))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m1072.bad beta1betaModes.m3204.bad addresses=true := by
  rw [←SignedMode3x1072.physical,←SignedMode3x3204.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x1072.values SignedMode3x3204.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3204
