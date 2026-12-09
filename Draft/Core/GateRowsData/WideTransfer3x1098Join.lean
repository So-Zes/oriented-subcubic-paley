module

public import Draft.Core.GateRowsData.WideTransfer3x1098Windows0
public import Draft.Core.GateRowsData.WideTransfer3x1098Windows1
public import Draft.Core.GateRowsData.WideTransfer3x1098Windows2
public import Draft.Core.GateRowsData.WideTransfer3x1098Windows3

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x1098

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x3178.values SignedMode3x1098.values locations 0 3423=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1664) (m:=1759) (ExceptionBlocks.window_join (start:=0) (n:=768) (m:=896) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) w0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) w128 w256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=256) w384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640))) (ExceptionBlocks.window_join (start:=768) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) w768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) w896 w1024)) (ExceptionBlocks.window_join (start:=1152) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) w1408 w1536)))) (ExceptionBlocks.window_join (start:=1664) (n:=896) (m:=863) (ExceptionBlocks.window_join (start:=1664) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=256) w1664 (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=128) w1792 w1920)) (ExceptionBlocks.window_join (start:=2048) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) w2048 w2176) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) w2304 w2432))) (ExceptionBlocks.window_join (start:=2560) (n:=384) (m:=479) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=256) w2560 (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=128) w2688 w2816)) (ExceptionBlocks.window_join (start:=2944) (n:=256) (m:=223) (ExceptionBlocks.window_join (start:=2944) (n:=128) (m:=128) w2944 w3072) (ExceptionBlocks.window_join (start:=3200) (n:=128) (m:=95) w3200 w3328)))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m3178.bad beta1betaModes.m1098.bad addresses=true := by
  rw [←SignedMode3x3178.physical,←SignedMode3x1098.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x3178.values SignedMode3x1098.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x1098
