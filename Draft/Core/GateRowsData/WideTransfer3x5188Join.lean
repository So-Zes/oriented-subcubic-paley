module

public import Draft.Core.GateRowsData.WideTransfer3x5188Windows0
public import Draft.Core.GateRowsData.WideTransfer3x5188Windows1
public import Draft.Core.GateRowsData.WideTransfer3x5188Windows2

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x5188

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x2622.values SignedMode3x5188.values locations 0 2298=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1152) (m:=1146) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) w256 w384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) w768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) w896 w1024)))) (ExceptionBlocks.window_join (start:=1152) (n:=512) (m:=634) (ExceptionBlocks.window_join (start:=1152) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) w1408 w1536)) (ExceptionBlocks.window_join (start:=1664) (n:=256) (m:=378) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) w1664 w1792) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=250) w1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=122) w2048 w2176)))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m2622.bad beta1betaModes.m5188.bad addresses=true := by
  rw [←SignedMode3x2622.physical,←SignedMode3x5188.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x2622.values SignedMode3x5188.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x5188
