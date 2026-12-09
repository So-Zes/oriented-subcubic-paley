module

public import Draft.Core.GateRowsData.WideTransfer3x358Windows0
public import Draft.Core.GateRowsData.WideTransfer3x358Windows1
public import Draft.Core.GateRowsData.WideTransfer3x358Windows2

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x358

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode1x1119.values SignedMode3x358.values locations 0 2688=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1280) (m:=1408) (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=640) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) w256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512))) (ExceptionBlocks.window_join (start:=640) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) w640 w768) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=256) w896 (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) w1024 w1152)))) (ExceptionBlocks.window_join (start:=1280) (n:=640) (m:=768) (ExceptionBlocks.window_join (start:=1280) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=256) w1536 (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) w1664 w1792))) (ExceptionBlocks.window_join (start:=1920) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=256) w1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) w2048 w2176)) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=256) w2304 (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=128) w2432 w2560)))))

theorem checked : Transfer.imagesAt transform (alpha1betaModes.m1119.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1119).kinds)) beta1betaModes.m358.bad addresses=true := by
  rw [←SignedMode1x1119.physical,←SignedMode3x358.physical,←locations_actual]
  apply ExceptionBlocks.images_mapped SignedMode1x1119.values SignedMode3x358.values locations (by decide +kernel)
  have equal : image=(fun v => transform (Transfer.reversedWord (stencil GateBits.models[1]! 1119).kinds v)) := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x358
