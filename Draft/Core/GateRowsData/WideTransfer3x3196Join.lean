module

public import Draft.Core.GateRowsData.WideTransfer3x3196Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3196Windows1
public import Draft.Core.GateRowsData.WideTransfer3x3196Windows2
public import Draft.Core.GateRowsData.WideTransfer3x3196Windows3
public import Draft.Core.GateRowsData.WideTransfer3x3196Windows4
public import Draft.Core.GateRowsData.WideTransfer3x3196Windows5

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3196

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x1090.values SignedMode3x3196.values locations 0 5851=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=2944) (m:=2907) (ExceptionBlocks.window_join (start:=0) (n:=1408) (m:=1536) (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=768) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) w256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512))) (ExceptionBlocks.window_join (start:=640) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=256) w640 (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) w768 w896)) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=256) w1024 (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280)))) (ExceptionBlocks.window_join (start:=1408) (n:=768) (m:=768) (ExceptionBlocks.window_join (start:=1408) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=256) w1408 (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) w1536 w1664)) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=256) w1792 (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=128) w1920 w2048))) (ExceptionBlocks.window_join (start:=2176) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=256) w2176 (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) w2304 w2432)) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=256) w2560 (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=128) w2688 w2816))))) (ExceptionBlocks.window_join (start:=2944) (n:=1408) (m:=1499) (ExceptionBlocks.window_join (start:=2944) (n:=640) (m:=768) (ExceptionBlocks.window_join (start:=2944) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=2944) (n:=128) (m:=128) w2944 w3072) (ExceptionBlocks.window_join (start:=3200) (n:=128) (m:=256) w3200 (ExceptionBlocks.window_join (start:=3328) (n:=128) (m:=128) w3328 w3456))) (ExceptionBlocks.window_join (start:=3584) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=3584) (n:=128) (m:=256) w3584 (ExceptionBlocks.window_join (start:=3712) (n:=128) (m:=128) w3712 w3840)) (ExceptionBlocks.window_join (start:=3968) (n:=128) (m:=256) w3968 (ExceptionBlocks.window_join (start:=4096) (n:=128) (m:=128) w4096 w4224)))) (ExceptionBlocks.window_join (start:=4352) (n:=768) (m:=731) (ExceptionBlocks.window_join (start:=4352) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=4352) (n:=128) (m:=256) w4352 (ExceptionBlocks.window_join (start:=4480) (n:=128) (m:=128) w4480 w4608)) (ExceptionBlocks.window_join (start:=4736) (n:=128) (m:=256) w4736 (ExceptionBlocks.window_join (start:=4864) (n:=128) (m:=128) w4864 w4992))) (ExceptionBlocks.window_join (start:=5120) (n:=384) (m:=347) (ExceptionBlocks.window_join (start:=5120) (n:=128) (m:=256) w5120 (ExceptionBlocks.window_join (start:=5248) (n:=128) (m:=128) w5248 w5376)) (ExceptionBlocks.window_join (start:=5504) (n:=128) (m:=219) w5504 (ExceptionBlocks.window_join (start:=5632) (n:=128) (m:=91) w5632 w5760))))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m1090.bad beta1betaModes.m3196.bad addresses=true := by
  rw [←SignedMode3x1090.physical,←SignedMode3x3196.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x1090.values SignedMode3x3196.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3196
