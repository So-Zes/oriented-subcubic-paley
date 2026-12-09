module

public import Draft.Core.GateRowsData.WideTransfer3x3754Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3754Windows1

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3754

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x2782.values SignedMode3x3754.values locations 0 2031=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1024) (m:=1007) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) w256 w384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) w768 w896))) (ExceptionBlocks.window_join (start:=1024) (n:=512) (m:=495) (ExceptionBlocks.window_join (start:=1024) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) w1024 w1152) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408)) (ExceptionBlocks.window_join (start:=1536) (n:=256) (m:=239) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) w1536 w1664) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=111) w1792 w1920))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m2782.bad beta1betaModes.m3754.bad addresses=true := by
  rw [←SignedMode3x2782.physical,←SignedMode3x3754.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x2782.values SignedMode3x3754.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3754
