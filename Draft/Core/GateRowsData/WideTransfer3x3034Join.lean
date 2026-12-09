module

public import Draft.Core.GateRowsData.WideTransfer3x3034Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3034Windows1
public import Draft.Core.GateRowsData.WideTransfer3x3034Windows2
public import Draft.Core.GateRowsData.WideTransfer3x3034Windows3

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3034

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x2548.values SignedMode3x3034.values locations 0 3834=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1920) (m:=1914) (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=1024) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) w0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) w128 w256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) w640 w768))) (ExceptionBlocks.window_join (start:=896) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=896) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) w896 w1024) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280)) (ExceptionBlocks.window_join (start:=1408) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) w1408 w1536) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) w1664 w1792)))) (ExceptionBlocks.window_join (start:=1920) (n:=896) (m:=1018) (ExceptionBlocks.window_join (start:=1920) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=256) w1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) w2048 w2176)) (ExceptionBlocks.window_join (start:=2304) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) w2304 w2432) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=128) w2560 w2688))) (ExceptionBlocks.window_join (start:=2816) (n:=512) (m:=506) (ExceptionBlocks.window_join (start:=2816) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2816) (n:=128) (m:=128) w2816 w2944) (ExceptionBlocks.window_join (start:=3072) (n:=128) (m:=128) w3072 w3200)) (ExceptionBlocks.window_join (start:=3328) (n:=256) (m:=250) (ExceptionBlocks.window_join (start:=3328) (n:=128) (m:=128) w3328 w3456) (ExceptionBlocks.window_join (start:=3584) (n:=128) (m:=122) w3584 w3712)))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m2548.bad beta1betaModes.m3034.bad addresses=true := by
  rw [←SignedMode3x2548.physical,←SignedMode3x3034.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x2548.values SignedMode3x3034.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3034
