module

public import Draft.Core.GateRowsData.WideTransfer3x426Windows0
public import Draft.Core.GateRowsData.WideTransfer3x426Windows1
public import Draft.Core.GateRowsData.WideTransfer3x426Windows2

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x426

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode1x1811.values SignedMode3x426.values locations 0 2190=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1152) (m:=1038) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=640) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) w256 w384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) w768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) w896 w1024)))) (ExceptionBlocks.window_join (start:=1152) (n:=512) (m:=526) (ExceptionBlocks.window_join (start:=1152) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) w1408 w1536)) (ExceptionBlocks.window_join (start:=1664) (n:=256) (m:=270) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) w1664 w1792) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=142) w1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=14) w2048 w2176)))))

theorem checked : Transfer.imagesAt transform (alpha1betaModes.m1811.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1811).kinds)) beta1betaModes.m426.bad addresses=true := by
  rw [←SignedMode1x1811.physical,←SignedMode3x426.physical,←locations_actual]
  apply ExceptionBlocks.images_mapped SignedMode1x1811.values SignedMode3x426.values locations (by decide +kernel)
  have equal : image=(fun v => transform (Transfer.reversedWord (stencil GateBits.models[1]! 1811).kinds v)) := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x426
