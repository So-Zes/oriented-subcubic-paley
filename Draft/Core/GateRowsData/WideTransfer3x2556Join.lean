module

public import Draft.Core.GateRowsData.WideTransfer3x2556Windows0
public import Draft.Core.GateRowsData.WideTransfer3x2556Windows1
public import Draft.Core.GateRowsData.WideTransfer3x2556Windows2

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x2556

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x3016.values SignedMode3x2556.values locations 0 2778=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1408) (m:=1370) (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=768) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) w256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512))) (ExceptionBlocks.window_join (start:=640) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=256) w640 (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) w768 w896)) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=256) w1024 (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280)))) (ExceptionBlocks.window_join (start:=1408) (n:=640) (m:=730) (ExceptionBlocks.window_join (start:=1408) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) w1408 w1536) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=256) w1664 (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=128) w1792 w1920))) (ExceptionBlocks.window_join (start:=2048) (n:=384) (m:=346) (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=256) w2048 (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=128) w2176 w2304)) (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=218) w2432 (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=90) w2560 w2688)))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m3016.bad beta1betaModes.m2556.bad addresses=true := by
  rw [←SignedMode3x3016.physical,←SignedMode3x2556.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x3016.values SignedMode3x2556.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x2556
