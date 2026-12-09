module

public import Draft.Core.GateRowsData.WideTransfer3x3892Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3892Windows1
public import Draft.Core.GateRowsData.WideTransfer3x3892Windows2

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3892

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x1326.values SignedMode3x3892.values locations 0 3027=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1536) (m:=1491) (ExceptionBlocks.window_join (start:=0) (n:=768) (m:=768) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) w0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) w128 w256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=256) w384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640))) (ExceptionBlocks.window_join (start:=768) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) w768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) w896 w1024)) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=256) w1152 (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408)))) (ExceptionBlocks.window_join (start:=1536) (n:=768) (m:=723) (ExceptionBlocks.window_join (start:=1536) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=256) w1536 (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) w1664 w1792)) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=256) w1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) w2048 w2176))) (ExceptionBlocks.window_join (start:=2304) (n:=384) (m:=339) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=256) w2304 (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=128) w2432 w2560)) (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=211) w2688 (ExceptionBlocks.window_join (start:=2816) (n:=128) (m:=83) w2816 w2944)))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m1326.bad beta1betaModes.m3892.bad addresses=true := by
  rw [←SignedMode3x1326.physical,←SignedMode3x3892.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x1326.values SignedMode3x3892.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3892
