module

public import Draft.Core.GateRowsData.WideTransfer3x3430Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3430Windows1

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3430

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x1810.values SignedMode3x3430.values locations 0 1725=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=829) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) w0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) w128 w256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) w640 w768))) (ExceptionBlocks.window_join (start:=896) (n:=384) (m:=445) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=256) w896 (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) w1024 w1152)) (ExceptionBlocks.window_join (start:=1280) (n:=256) (m:=189) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=61) w1536 w1664))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m1810.bad beta1betaModes.m3430.bad addresses=true := by
  rw [←SignedMode3x1810.physical,←SignedMode3x3430.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x1810.values SignedMode3x3430.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3430
