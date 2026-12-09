module

public import Draft.Core.GateRowsData.WideTransfer3x3190Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3190Windows1
public import Draft.Core.GateRowsData.WideTransfer3x3190Windows2
public import Draft.Core.GateRowsData.WideTransfer3x3190Windows3
public import Draft.Core.GateRowsData.WideTransfer3x3190Windows4
public import Draft.Core.GateRowsData.WideTransfer3x3190Windows5
public import Draft.Core.GateRowsData.WideTransfer3x3190Windows6
public import Draft.Core.GateRowsData.WideTransfer3x3190Windows7
public import Draft.Core.GateRowsData.WideTransfer3x3190Windows8

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3190

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x1084.values SignedMode3x3190.values locations 0 8865=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=4480) (m:=4385) (ExceptionBlocks.window_join (start:=0) (n:=2176) (m:=2304) (ExceptionBlocks.window_join (start:=0) (n:=1024) (m:=1152) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) w256 w384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) w768 w896))) (ExceptionBlocks.window_join (start:=1024) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=1024) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) w1024 w1152) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408)) (ExceptionBlocks.window_join (start:=1536) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) w1536 w1664) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=256) w1792 (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=128) w1920 w2048))))) (ExceptionBlocks.window_join (start:=2176) (n:=1152) (m:=1152) (ExceptionBlocks.window_join (start:=2176) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=2176) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=128) w2176 w2304) (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=128) w2432 w2560)) (ExceptionBlocks.window_join (start:=2688) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=128) w2688 w2816) (ExceptionBlocks.window_join (start:=2944) (n:=128) (m:=256) w2944 (ExceptionBlocks.window_join (start:=3072) (n:=128) (m:=128) w3072 w3200)))) (ExceptionBlocks.window_join (start:=3328) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=3328) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=3328) (n:=128) (m:=128) w3328 w3456) (ExceptionBlocks.window_join (start:=3584) (n:=128) (m:=128) w3584 w3712)) (ExceptionBlocks.window_join (start:=3840) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=3840) (n:=128) (m:=128) w3840 w3968) (ExceptionBlocks.window_join (start:=4096) (n:=128) (m:=256) w4096 (ExceptionBlocks.window_join (start:=4224) (n:=128) (m:=128) w4224 w4352)))))) (ExceptionBlocks.window_join (start:=4480) (n:=2176) (m:=2209) (ExceptionBlocks.window_join (start:=4480) (n:=1024) (m:=1152) (ExceptionBlocks.window_join (start:=4480) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=4480) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=4480) (n:=128) (m:=128) w4480 w4608) (ExceptionBlocks.window_join (start:=4736) (n:=128) (m:=128) w4736 w4864)) (ExceptionBlocks.window_join (start:=4992) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=4992) (n:=128) (m:=128) w4992 w5120) (ExceptionBlocks.window_join (start:=5248) (n:=128) (m:=128) w5248 w5376))) (ExceptionBlocks.window_join (start:=5504) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=5504) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=5504) (n:=128) (m:=128) w5504 w5632) (ExceptionBlocks.window_join (start:=5760) (n:=128) (m:=128) w5760 w5888)) (ExceptionBlocks.window_join (start:=6016) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=6016) (n:=128) (m:=128) w6016 w6144) (ExceptionBlocks.window_join (start:=6272) (n:=128) (m:=256) w6272 (ExceptionBlocks.window_join (start:=6400) (n:=128) (m:=128) w6400 w6528))))) (ExceptionBlocks.window_join (start:=6656) (n:=1152) (m:=1057) (ExceptionBlocks.window_join (start:=6656) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=6656) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=6656) (n:=128) (m:=128) w6656 w6784) (ExceptionBlocks.window_join (start:=6912) (n:=128) (m:=128) w6912 w7040)) (ExceptionBlocks.window_join (start:=7168) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=7168) (n:=128) (m:=128) w7168 w7296) (ExceptionBlocks.window_join (start:=7424) (n:=128) (m:=256) w7424 (ExceptionBlocks.window_join (start:=7552) (n:=128) (m:=128) w7552 w7680)))) (ExceptionBlocks.window_join (start:=7808) (n:=512) (m:=545) (ExceptionBlocks.window_join (start:=7808) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=7808) (n:=128) (m:=128) w7808 w7936) (ExceptionBlocks.window_join (start:=8064) (n:=128) (m:=128) w8064 w8192)) (ExceptionBlocks.window_join (start:=8320) (n:=256) (m:=289) (ExceptionBlocks.window_join (start:=8320) (n:=128) (m:=128) w8320 w8448) (ExceptionBlocks.window_join (start:=8576) (n:=128) (m:=161) w8576 (ExceptionBlocks.window_join (start:=8704) (n:=128) (m:=33) w8704 w8832)))))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m1084.bad beta1betaModes.m3190.bad addresses=true := by
  rw [←SignedMode3x1084.physical,←SignedMode3x3190.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x1084.values SignedMode3x3190.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3190
