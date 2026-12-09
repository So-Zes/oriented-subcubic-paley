module

public import Draft.Core.GateRowsData.WideTransfer3x2964Windows0
public import Draft.Core.GateRowsData.WideTransfer3x2964Windows1

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x2964

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode1x1085.values SignedMode3x2964.values locations 0 1875=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=979) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) w0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) w128 w256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) w640 w768))) (ExceptionBlocks.window_join (start:=896) (n:=512) (m:=467) (ExceptionBlocks.window_join (start:=896) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) w896 w1024) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280)) (ExceptionBlocks.window_join (start:=1408) (n:=256) (m:=211) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) w1408 w1536) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=83) w1664 w1792))))

theorem checked : Transfer.imagesAt transform alpha1betaModes.m1085.bad beta1betaModes.m2964.bad addresses=true := by
  rw [←SignedMode1x1085.physical,←SignedMode3x2964.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode1x1085.values SignedMode3x2964.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x2964
