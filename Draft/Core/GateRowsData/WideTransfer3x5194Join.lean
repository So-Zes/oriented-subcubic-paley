module

public import Draft.Core.GateRowsData.WideTransfer3x5194Windows0
public import Draft.Core.GateRowsData.WideTransfer3x5194Windows1
public import Draft.Core.GateRowsData.WideTransfer3x5194Windows2
public import Draft.Core.GateRowsData.WideTransfer3x5194Windows3
public import Draft.Core.GateRowsData.WideTransfer3x5194Windows4
public import Draft.Core.GateRowsData.WideTransfer3x5194Windows5

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x5194

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x2628.values SignedMode3x5194.values locations 0 5247=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=2560) (m:=2687) (ExceptionBlocks.window_join (start:=0) (n:=1280) (m:=1280) (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=640) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) w256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512))) (ExceptionBlocks.window_join (start:=640) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) w640 w768) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=256) w896 (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) w1024 w1152)))) (ExceptionBlocks.window_join (start:=1280) (n:=640) (m:=640) (ExceptionBlocks.window_join (start:=1280) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=256) w1536 (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) w1664 w1792))) (ExceptionBlocks.window_join (start:=1920) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=128) w1920 w2048) (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=256) w2176 (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) w2304 w2432))))) (ExceptionBlocks.window_join (start:=2560) (n:=1280) (m:=1407) (ExceptionBlocks.window_join (start:=2560) (n:=640) (m:=640) (ExceptionBlocks.window_join (start:=2560) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=128) w2560 w2688) (ExceptionBlocks.window_join (start:=2816) (n:=128) (m:=256) w2816 (ExceptionBlocks.window_join (start:=2944) (n:=128) (m:=128) w2944 w3072))) (ExceptionBlocks.window_join (start:=3200) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=3200) (n:=128) (m:=128) w3200 w3328) (ExceptionBlocks.window_join (start:=3456) (n:=128) (m:=256) w3456 (ExceptionBlocks.window_join (start:=3584) (n:=128) (m:=128) w3584 w3712)))) (ExceptionBlocks.window_join (start:=3840) (n:=640) (m:=767) (ExceptionBlocks.window_join (start:=3840) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=3840) (n:=128) (m:=128) w3840 w3968) (ExceptionBlocks.window_join (start:=4096) (n:=128) (m:=256) w4096 (ExceptionBlocks.window_join (start:=4224) (n:=128) (m:=128) w4224 w4352))) (ExceptionBlocks.window_join (start:=4480) (n:=384) (m:=383) (ExceptionBlocks.window_join (start:=4480) (n:=128) (m:=256) w4480 (ExceptionBlocks.window_join (start:=4608) (n:=128) (m:=128) w4608 w4736)) (ExceptionBlocks.window_join (start:=4864) (n:=128) (m:=255) w4864 (ExceptionBlocks.window_join (start:=4992) (n:=128) (m:=127) w4992 w5120))))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m2628.bad beta1betaModes.m5194.bad addresses=true := by
  rw [←SignedMode3x2628.physical,←SignedMode3x5194.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x2628.values SignedMode3x5194.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x5194
