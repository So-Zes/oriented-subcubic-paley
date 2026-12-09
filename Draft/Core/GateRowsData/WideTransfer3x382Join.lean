module

public import Draft.Core.GateRowsData.WideTransfer3x382Windows0
public import Draft.Core.GateRowsData.WideTransfer3x382Windows1

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x382

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode1x1101.values SignedMode3x382.values locations 0 1989=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1024) (m:=965) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) w256 w384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) w512 w640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) w768 w896))) (ExceptionBlocks.window_join (start:=1024) (n:=512) (m:=453) (ExceptionBlocks.window_join (start:=1024) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) w1024 w1152) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408)) (ExceptionBlocks.window_join (start:=1536) (n:=256) (m:=197) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) w1536 w1664) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=69) w1792 w1920))))

theorem checked : Transfer.imagesAt transform (alpha1betaModes.m1101.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1101).kinds)) beta1betaModes.m382.bad addresses=true := by
  rw [←SignedMode1x1101.physical,←SignedMode3x382.physical,←locations_actual]
  apply ExceptionBlocks.images_mapped SignedMode1x1101.values SignedMode3x382.values locations (by decide +kernel)
  have equal : image=(fun v => transform (Transfer.reversedWord (stencil GateBits.models[1]! 1101).kinds v)) := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x382
