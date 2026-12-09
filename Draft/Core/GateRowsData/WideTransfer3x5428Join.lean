module

public import Draft.Core.GateRowsData.WideTransfer3x5428Windows0
public import Draft.Core.GateRowsData.WideTransfer3x5428Windows1
public import Draft.Core.GateRowsData.WideTransfer3x5428Windows2
public import Draft.Core.GateRowsData.WideTransfer3x5428Windows3
public import Draft.Core.GateRowsData.WideTransfer3x5428Windows4

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x5428

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x3348.values SignedMode3x5428.values locations 0 4152=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=2048) (m:=2104) (ExceptionBlocks.window_join (start:=0) (n:=1024) (m:=1024) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) w256 w384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) w768 w896))) (ExceptionBlocks.window_join (start:=1024) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=1024) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) w1024 w1152) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408)) (ExceptionBlocks.window_join (start:=1536) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) w1536 w1664) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=128) w1792 w1920)))) (ExceptionBlocks.window_join (start:=2048) (n:=1024) (m:=1080) (ExceptionBlocks.window_join (start:=2048) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=2048) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) w2048 w2176) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) w2304 w2432)) (ExceptionBlocks.window_join (start:=2560) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=128) w2560 w2688) (ExceptionBlocks.window_join (start:=2816) (n:=128) (m:=128) w2816 w2944))) (ExceptionBlocks.window_join (start:=3072) (n:=512) (m:=568) (ExceptionBlocks.window_join (start:=3072) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=3072) (n:=128) (m:=128) w3072 w3200) (ExceptionBlocks.window_join (start:=3328) (n:=128) (m:=128) w3328 w3456)) (ExceptionBlocks.window_join (start:=3584) (n:=256) (m:=312) (ExceptionBlocks.window_join (start:=3584) (n:=128) (m:=128) w3584 w3712) (ExceptionBlocks.window_join (start:=3840) (n:=128) (m:=184) w3840 (ExceptionBlocks.window_join (start:=3968) (n:=128) (m:=56) w3968 w4096))))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m3348.bad beta1betaModes.m5428.bad addresses=true := by
  rw [←SignedMode3x3348.physical,←SignedMode3x5428.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x3348.values SignedMode3x5428.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x5428
