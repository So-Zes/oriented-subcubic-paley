module

public import Draft.Core.GateRowsData.WideTransfer3x3010Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3010Windows1
public import Draft.Core.GateRowsData.WideTransfer3x3010Windows2
public import Draft.Core.GateRowsData.WideTransfer3x3010Windows3
public import Draft.Core.GateRowsData.WideTransfer3x3010Windows4
public import Draft.Core.GateRowsData.WideTransfer3x3010Windows5
public import Draft.Core.GateRowsData.WideTransfer3x3010Windows6
public import Draft.Core.GateRowsData.WideTransfer3x3010Windows7
public import Draft.Core.GateRowsData.WideTransfer3x3010Windows8

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3010

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x2550.values SignedMode3x3010.values locations 0 8193=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=4096) (m:=4097) (ExceptionBlocks.window_join (start:=0) (n:=2048) (m:=2048) (ExceptionBlocks.window_join (start:=0) (n:=1024) (m:=1024) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) w256 w384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) w768 w896))) (ExceptionBlocks.window_join (start:=1024) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=1024) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) w1024 w1152) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408)) (ExceptionBlocks.window_join (start:=1536) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) w1536 w1664) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=128) w1792 w1920)))) (ExceptionBlocks.window_join (start:=2048) (n:=1024) (m:=1024) (ExceptionBlocks.window_join (start:=2048) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=2048) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) w2048 w2176) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) w2304 w2432)) (ExceptionBlocks.window_join (start:=2560) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=128) w2560 w2688) (ExceptionBlocks.window_join (start:=2816) (n:=128) (m:=128) w2816 w2944))) (ExceptionBlocks.window_join (start:=3072) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=3072) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=3072) (n:=128) (m:=128) w3072 w3200) (ExceptionBlocks.window_join (start:=3328) (n:=128) (m:=128) w3328 w3456)) (ExceptionBlocks.window_join (start:=3584) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=3584) (n:=128) (m:=128) w3584 w3712) (ExceptionBlocks.window_join (start:=3840) (n:=128) (m:=128) w3840 w3968))))) (ExceptionBlocks.window_join (start:=4096) (n:=2048) (m:=2049) (ExceptionBlocks.window_join (start:=4096) (n:=1024) (m:=1024) (ExceptionBlocks.window_join (start:=4096) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=4096) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=4096) (n:=128) (m:=128) w4096 w4224) (ExceptionBlocks.window_join (start:=4352) (n:=128) (m:=128) w4352 w4480)) (ExceptionBlocks.window_join (start:=4608) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=4608) (n:=128) (m:=128) w4608 w4736) (ExceptionBlocks.window_join (start:=4864) (n:=128) (m:=128) w4864 w4992))) (ExceptionBlocks.window_join (start:=5120) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=5120) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=5120) (n:=128) (m:=128) w5120 w5248) (ExceptionBlocks.window_join (start:=5376) (n:=128) (m:=128) w5376 w5504)) (ExceptionBlocks.window_join (start:=5632) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=5632) (n:=128) (m:=128) w5632 w5760) (ExceptionBlocks.window_join (start:=5888) (n:=128) (m:=128) w5888 w6016)))) (ExceptionBlocks.window_join (start:=6144) (n:=1024) (m:=1025) (ExceptionBlocks.window_join (start:=6144) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=6144) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=6144) (n:=128) (m:=128) w6144 w6272) (ExceptionBlocks.window_join (start:=6400) (n:=128) (m:=128) w6400 w6528)) (ExceptionBlocks.window_join (start:=6656) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=6656) (n:=128) (m:=128) w6656 w6784) (ExceptionBlocks.window_join (start:=6912) (n:=128) (m:=128) w6912 w7040))) (ExceptionBlocks.window_join (start:=7168) (n:=512) (m:=513) (ExceptionBlocks.window_join (start:=7168) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=7168) (n:=128) (m:=128) w7168 w7296) (ExceptionBlocks.window_join (start:=7424) (n:=128) (m:=128) w7424 w7552)) (ExceptionBlocks.window_join (start:=7680) (n:=256) (m:=257) (ExceptionBlocks.window_join (start:=7680) (n:=128) (m:=128) w7680 w7808) (ExceptionBlocks.window_join (start:=7936) (n:=128) (m:=129) w7936 (ExceptionBlocks.window_join (start:=8064) (n:=128) (m:=1) w8064 w8192)))))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m2550.bad beta1betaModes.m3010.bad addresses=true := by
  rw [←SignedMode3x2550.physical,←SignedMode3x3010.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x2550.values SignedMode3x3010.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3010
