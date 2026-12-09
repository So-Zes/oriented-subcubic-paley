module

public import Draft.Core.GateRowsData.WideTransfer3x3270Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3270Windows1
public import Draft.Core.GateRowsData.WideTransfer3x3270Windows2
public import Draft.Core.GateRowsData.WideTransfer3x3270Windows3
public import Draft.Core.GateRowsData.WideTransfer3x3270Windows4

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3270

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x3244.values SignedMode3x3270.values locations 0 4659=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=2304) (m:=2355) (ExceptionBlocks.window_join (start:=0) (n:=1152) (m:=1152) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) w256 w384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) w768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) w896 w1024)))) (ExceptionBlocks.window_join (start:=1152) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=1152) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) w1408 w1536)) (ExceptionBlocks.window_join (start:=1664) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) w1664 w1792) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=256) w1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) w2048 w2176))))) (ExceptionBlocks.window_join (start:=2304) (n:=1152) (m:=1203) (ExceptionBlocks.window_join (start:=2304) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=2304) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) w2304 w2432) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=128) w2560 w2688)) (ExceptionBlocks.window_join (start:=2816) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=2816) (n:=128) (m:=128) w2816 w2944) (ExceptionBlocks.window_join (start:=3072) (n:=128) (m:=256) w3072 (ExceptionBlocks.window_join (start:=3200) (n:=128) (m:=128) w3200 w3328)))) (ExceptionBlocks.window_join (start:=3456) (n:=640) (m:=563) (ExceptionBlocks.window_join (start:=3456) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=3456) (n:=128) (m:=128) w3456 w3584) (ExceptionBlocks.window_join (start:=3712) (n:=128) (m:=256) w3712 (ExceptionBlocks.window_join (start:=3840) (n:=128) (m:=128) w3840 w3968))) (ExceptionBlocks.window_join (start:=4096) (n:=256) (m:=307) (ExceptionBlocks.window_join (start:=4096) (n:=128) (m:=128) w4096 w4224) (ExceptionBlocks.window_join (start:=4352) (n:=128) (m:=179) w4352 (ExceptionBlocks.window_join (start:=4480) (n:=128) (m:=51) w4480 w4608))))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m3244.bad beta1betaModes.m3270.bad addresses=true := by
  rw [←SignedMode3x3244.physical,←SignedMode3x3270.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x3244.values SignedMode3x3270.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3270
