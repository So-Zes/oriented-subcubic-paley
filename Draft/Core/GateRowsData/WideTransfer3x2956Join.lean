module

public import Draft.Core.GateRowsData.WideTransfer3x2956Windows0
public import Draft.Core.GateRowsData.WideTransfer3x2956Windows1
public import Draft.Core.GateRowsData.WideTransfer3x2956Windows10
public import Draft.Core.GateRowsData.WideTransfer3x2956Windows2
public import Draft.Core.GateRowsData.WideTransfer3x2956Windows3
public import Draft.Core.GateRowsData.WideTransfer3x2956Windows4
public import Draft.Core.GateRowsData.WideTransfer3x2956Windows5
public import Draft.Core.GateRowsData.WideTransfer3x2956Windows6
public import Draft.Core.GateRowsData.WideTransfer3x2956Windows7
public import Draft.Core.GateRowsData.WideTransfer3x2956Windows8
public import Draft.Core.GateRowsData.WideTransfer3x2956Windows9

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x2956

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode1x1093.values SignedMode3x2956.values locations 0 10734=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=5376) (m:=5358) (ExceptionBlocks.window_join (start:=0) (n:=2688) (m:=2688) (ExceptionBlocks.window_join (start:=0) (n:=1280) (m:=1408) (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=640) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) w256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512))) (ExceptionBlocks.window_join (start:=640) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) w640 w768) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=256) w896 (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) w1024 w1152)))) (ExceptionBlocks.window_join (start:=1280) (n:=640) (m:=768) (ExceptionBlocks.window_join (start:=1280) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=256) w1536 (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) w1664 w1792))) (ExceptionBlocks.window_join (start:=1920) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=256) w1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) w2048 w2176)) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=256) w2304 (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=128) w2432 w2560))))) (ExceptionBlocks.window_join (start:=2688) (n:=1280) (m:=1408) (ExceptionBlocks.window_join (start:=2688) (n:=640) (m:=640) (ExceptionBlocks.window_join (start:=2688) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=128) w2688 w2816) (ExceptionBlocks.window_join (start:=2944) (n:=128) (m:=256) w2944 (ExceptionBlocks.window_join (start:=3072) (n:=128) (m:=128) w3072 w3200))) (ExceptionBlocks.window_join (start:=3328) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=3328) (n:=128) (m:=128) w3328 w3456) (ExceptionBlocks.window_join (start:=3584) (n:=128) (m:=256) w3584 (ExceptionBlocks.window_join (start:=3712) (n:=128) (m:=128) w3712 w3840)))) (ExceptionBlocks.window_join (start:=3968) (n:=640) (m:=768) (ExceptionBlocks.window_join (start:=3968) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=3968) (n:=128) (m:=128) w3968 w4096) (ExceptionBlocks.window_join (start:=4224) (n:=128) (m:=256) w4224 (ExceptionBlocks.window_join (start:=4352) (n:=128) (m:=128) w4352 w4480))) (ExceptionBlocks.window_join (start:=4608) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=4608) (n:=128) (m:=256) w4608 (ExceptionBlocks.window_join (start:=4736) (n:=128) (m:=128) w4736 w4864)) (ExceptionBlocks.window_join (start:=4992) (n:=128) (m:=256) w4992 (ExceptionBlocks.window_join (start:=5120) (n:=128) (m:=128) w5120 w5248)))))) (ExceptionBlocks.window_join (start:=5376) (n:=2688) (m:=2670) (ExceptionBlocks.window_join (start:=5376) (n:=1280) (m:=1408) (ExceptionBlocks.window_join (start:=5376) (n:=640) (m:=640) (ExceptionBlocks.window_join (start:=5376) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=5376) (n:=128) (m:=128) w5376 w5504) (ExceptionBlocks.window_join (start:=5632) (n:=128) (m:=256) w5632 (ExceptionBlocks.window_join (start:=5760) (n:=128) (m:=128) w5760 w5888))) (ExceptionBlocks.window_join (start:=6016) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=6016) (n:=128) (m:=128) w6016 w6144) (ExceptionBlocks.window_join (start:=6272) (n:=128) (m:=256) w6272 (ExceptionBlocks.window_join (start:=6400) (n:=128) (m:=128) w6400 w6528)))) (ExceptionBlocks.window_join (start:=6656) (n:=640) (m:=768) (ExceptionBlocks.window_join (start:=6656) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=6656) (n:=128) (m:=128) w6656 w6784) (ExceptionBlocks.window_join (start:=6912) (n:=128) (m:=256) w6912 (ExceptionBlocks.window_join (start:=7040) (n:=128) (m:=128) w7040 w7168))) (ExceptionBlocks.window_join (start:=7296) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=7296) (n:=128) (m:=256) w7296 (ExceptionBlocks.window_join (start:=7424) (n:=128) (m:=128) w7424 w7552)) (ExceptionBlocks.window_join (start:=7680) (n:=128) (m:=256) w7680 (ExceptionBlocks.window_join (start:=7808) (n:=128) (m:=128) w7808 w7936))))) (ExceptionBlocks.window_join (start:=8064) (n:=1280) (m:=1390) (ExceptionBlocks.window_join (start:=8064) (n:=640) (m:=640) (ExceptionBlocks.window_join (start:=8064) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=8064) (n:=128) (m:=128) w8064 w8192) (ExceptionBlocks.window_join (start:=8320) (n:=128) (m:=256) w8320 (ExceptionBlocks.window_join (start:=8448) (n:=128) (m:=128) w8448 w8576))) (ExceptionBlocks.window_join (start:=8704) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=8704) (n:=128) (m:=128) w8704 w8832) (ExceptionBlocks.window_join (start:=8960) (n:=128) (m:=256) w8960 (ExceptionBlocks.window_join (start:=9088) (n:=128) (m:=128) w9088 w9216)))) (ExceptionBlocks.window_join (start:=9344) (n:=640) (m:=750) (ExceptionBlocks.window_join (start:=9344) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=9344) (n:=128) (m:=128) w9344 w9472) (ExceptionBlocks.window_join (start:=9600) (n:=128) (m:=256) w9600 (ExceptionBlocks.window_join (start:=9728) (n:=128) (m:=128) w9728 w9856))) (ExceptionBlocks.window_join (start:=9984) (n:=384) (m:=366) (ExceptionBlocks.window_join (start:=9984) (n:=128) (m:=256) w9984 (ExceptionBlocks.window_join (start:=10112) (n:=128) (m:=128) w10112 w10240)) (ExceptionBlocks.window_join (start:=10368) (n:=128) (m:=238) w10368 (ExceptionBlocks.window_join (start:=10496) (n:=128) (m:=110) w10496 w10624)))))))

theorem checked : Transfer.imagesAt transform alpha1betaModes.m1093.bad beta1betaModes.m2956.bad addresses=true := by
  rw [←SignedMode1x1093.physical,←SignedMode3x2956.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode1x1093.values SignedMode3x2956.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x2956
