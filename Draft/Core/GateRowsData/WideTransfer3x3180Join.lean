module

public import Draft.Core.GateRowsData.WideTransfer3x3180Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3180Windows1
public import Draft.Core.GateRowsData.WideTransfer3x3180Windows2
public import Draft.Core.GateRowsData.WideTransfer3x3180Windows3

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3180

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x1074.values SignedMode3x3180.values locations 0 3550=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1792) (m:=1758) (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=896) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) w0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) w128 w256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) w640 w768))) (ExceptionBlocks.window_join (start:=896) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=256) w896 (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) w1024 w1152)) (ExceptionBlocks.window_join (start:=1280) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) w1536 w1664)))) (ExceptionBlocks.window_join (start:=1792) (n:=896) (m:=862) (ExceptionBlocks.window_join (start:=1792) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=256) w1792 (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=128) w1920 w2048)) (ExceptionBlocks.window_join (start:=2176) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=128) w2176 w2304) (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=128) w2432 w2560))) (ExceptionBlocks.window_join (start:=2688) (n:=384) (m:=478) (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=256) w2688 (ExceptionBlocks.window_join (start:=2816) (n:=128) (m:=128) w2816 w2944)) (ExceptionBlocks.window_join (start:=3072) (n:=256) (m:=222) (ExceptionBlocks.window_join (start:=3072) (n:=128) (m:=128) w3072 w3200) (ExceptionBlocks.window_join (start:=3328) (n:=128) (m:=94) w3328 w3456)))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m1074.bad beta1betaModes.m3180.bad addresses=true := by
  rw [←SignedMode3x1074.physical,←SignedMode3x3180.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x1074.values SignedMode3x3180.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3180
