module

public import Draft.Core.GateRowsData.WideTransfer3x2974Windows0
public import Draft.Core.GateRowsData.WideTransfer3x2974Windows1
public import Draft.Core.GateRowsData.WideTransfer3x2974Windows2

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x2974

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode1x1095.values SignedMode3x2974.values locations 0 2409=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1152) (m:=1257) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) w256 w384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) w768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) w896 w1024)))) (ExceptionBlocks.window_join (start:=1152) (n:=640) (m:=617) (ExceptionBlocks.window_join (start:=1152) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=256) w1408 (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) w1536 w1664))) (ExceptionBlocks.window_join (start:=1792) (n:=256) (m:=361) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=128) w1792 w1920) (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=233) w2048 (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=105) w2176 w2304)))))

theorem checked : Transfer.imagesAt transform alpha1betaModes.m1095.bad beta1betaModes.m2974.bad addresses=true := by
  rw [←SignedMode1x1095.physical,←SignedMode3x2974.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode1x1095.values SignedMode3x2974.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x2974
