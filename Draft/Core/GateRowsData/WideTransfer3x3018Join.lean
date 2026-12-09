module

public import Draft.Core.GateRowsData.WideTransfer3x3018Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3018Windows1
public import Draft.Core.GateRowsData.WideTransfer3x3018Windows2
public import Draft.Core.GateRowsData.WideTransfer3x3018Windows3

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3018

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x2532.values SignedMode3x3018.values locations 0 3216=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1664) (m:=1552) (ExceptionBlocks.window_join (start:=0) (n:=768) (m:=896) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) w0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) w128 w256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=256) w384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640))) (ExceptionBlocks.window_join (start:=768) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) w768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) w896 w1024)) (ExceptionBlocks.window_join (start:=1152) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) w1408 w1536)))) (ExceptionBlocks.window_join (start:=1664) (n:=768) (m:=784) (ExceptionBlocks.window_join (start:=1664) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=256) w1664 (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=128) w1792 w1920)) (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=256) w2048 (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=128) w2176 w2304))) (ExceptionBlocks.window_join (start:=2432) (n:=384) (m:=400) (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=256) w2432 (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=128) w2560 w2688)) (ExceptionBlocks.window_join (start:=2816) (n:=256) (m:=144) (ExceptionBlocks.window_join (start:=2816) (n:=128) (m:=128) w2816 w2944) (ExceptionBlocks.window_join (start:=3072) (n:=128) (m:=16) w3072 w3200)))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m2532.bad beta1betaModes.m3018.bad addresses=true := by
  rw [←SignedMode3x2532.physical,←SignedMode3x3018.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x2532.values SignedMode3x3018.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3018
