module

public import Draft.Core.GateRowsData.WideTransfer3x5350Windows0
public import Draft.Core.GateRowsData.WideTransfer3x5350Windows1
public import Draft.Core.GateRowsData.WideTransfer3x5350Windows2

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x5350

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x1164.values SignedMode3x5350.values locations 0 2925=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1408) (m:=1517) (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=768) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) w256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512))) (ExceptionBlocks.window_join (start:=640) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=256) w640 (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) w768 w896)) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=256) w1024 (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280)))) (ExceptionBlocks.window_join (start:=1408) (n:=768) (m:=749) (ExceptionBlocks.window_join (start:=1408) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=256) w1408 (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) w1536 w1664)) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=256) w1792 (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=128) w1920 w2048))) (ExceptionBlocks.window_join (start:=2176) (n:=384) (m:=365) (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=256) w2176 (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) w2304 w2432)) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=237) w2560 (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=109) w2688 w2816)))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m1164.bad beta1betaModes.m5350.bad addresses=true := by
  rw [←SignedMode3x1164.physical,←SignedMode3x5350.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x1164.values SignedMode3x5350.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x5350
