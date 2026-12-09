module

public import Draft.Core.GateRowsData.WideTransfer3x3036Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3036Windows1
public import Draft.Core.GateRowsData.WideTransfer3x3036Windows2
public import Draft.Core.GateRowsData.WideTransfer3x3036Windows3
public import Draft.Core.GateRowsData.WideTransfer3x3036Windows4

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3036

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x2524.values SignedMode3x3036.values locations 0 4779=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=2432) (m:=2347) (ExceptionBlocks.window_join (start:=0) (n:=1152) (m:=1280) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) w256 w384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) w768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) w896 w1024)))) (ExceptionBlocks.window_join (start:=1152) (n:=640) (m:=640) (ExceptionBlocks.window_join (start:=1152) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=256) w1408 (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) w1536 w1664))) (ExceptionBlocks.window_join (start:=1792) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=128) w1792 w1920) (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=256) w2048 (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=128) w2176 w2304))))) (ExceptionBlocks.window_join (start:=2432) (n:=1152) (m:=1195) (ExceptionBlocks.window_join (start:=2432) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=2432) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=128) w2432 w2560) (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=128) w2688 w2816)) (ExceptionBlocks.window_join (start:=2944) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=2944) (n:=128) (m:=128) w2944 w3072) (ExceptionBlocks.window_join (start:=3200) (n:=128) (m:=256) w3200 (ExceptionBlocks.window_join (start:=3328) (n:=128) (m:=128) w3328 w3456)))) (ExceptionBlocks.window_join (start:=3584) (n:=640) (m:=555) (ExceptionBlocks.window_join (start:=3584) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=3584) (n:=128) (m:=128) w3584 w3712) (ExceptionBlocks.window_join (start:=3840) (n:=128) (m:=256) w3840 (ExceptionBlocks.window_join (start:=3968) (n:=128) (m:=128) w3968 w4096))) (ExceptionBlocks.window_join (start:=4224) (n:=256) (m:=299) (ExceptionBlocks.window_join (start:=4224) (n:=128) (m:=128) w4224 w4352) (ExceptionBlocks.window_join (start:=4480) (n:=128) (m:=171) w4480 (ExceptionBlocks.window_join (start:=4608) (n:=128) (m:=43) w4608 w4736))))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m2524.bad beta1betaModes.m3036.bad addresses=true := by
  rw [←SignedMode3x2524.physical,←SignedMode3x3036.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x2524.values SignedMode3x3036.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3036
