module

public import Draft.Core.GateRowsData.WideTransfer3x3978Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3978Windows1
public import Draft.Core.GateRowsData.WideTransfer3x3978Windows2
public import Draft.Core.GateRowsData.WideTransfer3x3978Windows3
public import Draft.Core.GateRowsData.WideTransfer3x3978Windows4

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3978

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x3492.values SignedMode3x3978.values locations 0 4515=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=2304) (m:=2211) (ExceptionBlocks.window_join (start:=0) (n:=1152) (m:=1152) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) w256 w384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) w768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) w896 w1024)))) (ExceptionBlocks.window_join (start:=1152) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=1152) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) w1408 w1536)) (ExceptionBlocks.window_join (start:=1664) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) w1664 w1792) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=256) w1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) w2048 w2176))))) (ExceptionBlocks.window_join (start:=2304) (n:=1152) (m:=1059) (ExceptionBlocks.window_join (start:=2304) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=2304) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) w2304 w2432) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=128) w2560 w2688)) (ExceptionBlocks.window_join (start:=2816) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=2816) (n:=128) (m:=128) w2816 w2944) (ExceptionBlocks.window_join (start:=3072) (n:=128) (m:=256) w3072 (ExceptionBlocks.window_join (start:=3200) (n:=128) (m:=128) w3200 w3328)))) (ExceptionBlocks.window_join (start:=3456) (n:=512) (m:=547) (ExceptionBlocks.window_join (start:=3456) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=3456) (n:=128) (m:=128) w3456 w3584) (ExceptionBlocks.window_join (start:=3712) (n:=128) (m:=128) w3712 w3840)) (ExceptionBlocks.window_join (start:=3968) (n:=256) (m:=291) (ExceptionBlocks.window_join (start:=3968) (n:=128) (m:=128) w3968 w4096) (ExceptionBlocks.window_join (start:=4224) (n:=128) (m:=163) w4224 (ExceptionBlocks.window_join (start:=4352) (n:=128) (m:=35) w4352 w4480))))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m3492.bad beta1betaModes.m3978.bad addresses=true := by
  rw [←SignedMode3x3492.physical,←SignedMode3x3978.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x3492.values SignedMode3x3978.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3978
