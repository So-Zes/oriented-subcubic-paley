module

public import Draft.Core.GateRowsData.WideTransfer3x418Windows0
public import Draft.Core.GateRowsData.WideTransfer3x418Windows1

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x418

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode1x1813.values SignedMode3x418.values locations 0 1905=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=1009) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) w0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) w128 w256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) w640 w768))) (ExceptionBlocks.window_join (start:=896) (n:=512) (m:=497) (ExceptionBlocks.window_join (start:=896) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) w896 w1024) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280)) (ExceptionBlocks.window_join (start:=1408) (n:=256) (m:=241) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) w1408 w1536) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=113) w1664 w1792))))

theorem checked : Transfer.imagesAt transform (alpha1betaModes.m1813.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1813).kinds)) beta1betaModes.m418.bad addresses=true := by
  rw [←SignedMode1x1813.physical,←SignedMode3x418.physical,←locations_actual]
  apply ExceptionBlocks.images_mapped SignedMode1x1813.values SignedMode3x418.values locations (by decide +kernel)
  have equal : image=(fun v => transform (Transfer.reversedWord (stencil GateBits.models[1]! 1813).kinds v)) := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x418
