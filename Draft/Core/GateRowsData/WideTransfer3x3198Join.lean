module

public import Draft.Core.GateRowsData.WideTransfer3x3198Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3198Windows1
public import Draft.Core.GateRowsData.WideTransfer3x3198Windows2
public import Draft.Core.GateRowsData.WideTransfer3x3198Windows3
public import Draft.Core.GateRowsData.WideTransfer3x3198Windows4
public import Draft.Core.GateRowsData.WideTransfer3x3198Windows5
public import Draft.Core.GateRowsData.WideTransfer3x3198Windows6

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3198

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x1066.values SignedMode3x3198.values locations 0 6183=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=3072) (m:=3111) (ExceptionBlocks.window_join (start:=0) (n:=1536) (m:=1536) (ExceptionBlocks.window_join (start:=0) (n:=768) (m:=768) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) w0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) w128 w256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=256) w384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640))) (ExceptionBlocks.window_join (start:=768) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) w768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) w896 w1024)) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=256) w1152 (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408)))) (ExceptionBlocks.window_join (start:=1536) (n:=768) (m:=768) (ExceptionBlocks.window_join (start:=1536) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=256) w1536 (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) w1664 w1792)) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=256) w1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) w2048 w2176))) (ExceptionBlocks.window_join (start:=2304) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=256) w2304 (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=128) w2432 w2560)) (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=256) w2688 (ExceptionBlocks.window_join (start:=2816) (n:=128) (m:=128) w2816 w2944))))) (ExceptionBlocks.window_join (start:=3072) (n:=1536) (m:=1575) (ExceptionBlocks.window_join (start:=3072) (n:=768) (m:=768) (ExceptionBlocks.window_join (start:=3072) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=3072) (n:=128) (m:=256) w3072 (ExceptionBlocks.window_join (start:=3200) (n:=128) (m:=128) w3200 w3328)) (ExceptionBlocks.window_join (start:=3456) (n:=128) (m:=256) w3456 (ExceptionBlocks.window_join (start:=3584) (n:=128) (m:=128) w3584 w3712))) (ExceptionBlocks.window_join (start:=3840) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=3840) (n:=128) (m:=256) w3840 (ExceptionBlocks.window_join (start:=3968) (n:=128) (m:=128) w3968 w4096)) (ExceptionBlocks.window_join (start:=4224) (n:=128) (m:=256) w4224 (ExceptionBlocks.window_join (start:=4352) (n:=128) (m:=128) w4352 w4480)))) (ExceptionBlocks.window_join (start:=4608) (n:=768) (m:=807) (ExceptionBlocks.window_join (start:=4608) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=4608) (n:=128) (m:=256) w4608 (ExceptionBlocks.window_join (start:=4736) (n:=128) (m:=128) w4736 w4864)) (ExceptionBlocks.window_join (start:=4992) (n:=128) (m:=256) w4992 (ExceptionBlocks.window_join (start:=5120) (n:=128) (m:=128) w5120 w5248))) (ExceptionBlocks.window_join (start:=5376) (n:=384) (m:=423) (ExceptionBlocks.window_join (start:=5376) (n:=128) (m:=256) w5376 (ExceptionBlocks.window_join (start:=5504) (n:=128) (m:=128) w5504 w5632)) (ExceptionBlocks.window_join (start:=5760) (n:=256) (m:=167) (ExceptionBlocks.window_join (start:=5760) (n:=128) (m:=128) w5760 w5888) (ExceptionBlocks.window_join (start:=6016) (n:=128) (m:=39) w6016 w6144))))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m1066.bad beta1betaModes.m3198.bad addresses=true := by
  rw [←SignedMode3x1066.physical,←SignedMode3x3198.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x1066.values SignedMode3x3198.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3198
