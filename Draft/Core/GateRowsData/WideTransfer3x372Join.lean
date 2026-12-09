module

public import Draft.Core.GateRowsData.WideTransfer3x372Windows0
public import Draft.Core.GateRowsData.WideTransfer3x372Windows1
public import Draft.Core.GateRowsData.WideTransfer3x372Windows2
public import Draft.Core.GateRowsData.WideTransfer3x372Windows3
public import Draft.Core.GateRowsData.WideTransfer3x372Windows4
public import Draft.Core.GateRowsData.WideTransfer3x372Windows5

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x372

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode1x1091.values SignedMode3x372.values locations 0 5637=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=2816) (m:=2821) (ExceptionBlocks.window_join (start:=0) (n:=1408) (m:=1408) (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=768) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) w256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512))) (ExceptionBlocks.window_join (start:=640) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=256) w640 (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) w768 w896)) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=256) w1024 (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) w1152 w1280)))) (ExceptionBlocks.window_join (start:=1408) (n:=640) (m:=768) (ExceptionBlocks.window_join (start:=1408) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) w1408 w1536) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=256) w1664 (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=128) w1792 w1920))) (ExceptionBlocks.window_join (start:=2048) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=256) w2048 (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=128) w2176 w2304)) (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=256) w2432 (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=128) w2560 w2688))))) (ExceptionBlocks.window_join (start:=2816) (n:=1408) (m:=1413) (ExceptionBlocks.window_join (start:=2816) (n:=640) (m:=768) (ExceptionBlocks.window_join (start:=2816) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=2816) (n:=128) (m:=128) w2816 w2944) (ExceptionBlocks.window_join (start:=3072) (n:=128) (m:=256) w3072 (ExceptionBlocks.window_join (start:=3200) (n:=128) (m:=128) w3200 w3328))) (ExceptionBlocks.window_join (start:=3456) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=3456) (n:=128) (m:=256) w3456 (ExceptionBlocks.window_join (start:=3584) (n:=128) (m:=128) w3584 w3712)) (ExceptionBlocks.window_join (start:=3840) (n:=128) (m:=256) w3840 (ExceptionBlocks.window_join (start:=3968) (n:=128) (m:=128) w3968 w4096)))) (ExceptionBlocks.window_join (start:=4224) (n:=768) (m:=645) (ExceptionBlocks.window_join (start:=4224) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=4224) (n:=128) (m:=256) w4224 (ExceptionBlocks.window_join (start:=4352) (n:=128) (m:=128) w4352 w4480)) (ExceptionBlocks.window_join (start:=4608) (n:=128) (m:=256) w4608 (ExceptionBlocks.window_join (start:=4736) (n:=128) (m:=128) w4736 w4864))) (ExceptionBlocks.window_join (start:=4992) (n:=384) (m:=261) (ExceptionBlocks.window_join (start:=4992) (n:=128) (m:=256) w4992 (ExceptionBlocks.window_join (start:=5120) (n:=128) (m:=128) w5120 w5248)) (ExceptionBlocks.window_join (start:=5376) (n:=128) (m:=133) w5376 (ExceptionBlocks.window_join (start:=5504) (n:=128) (m:=5) w5504 w5632))))))

theorem checked : Transfer.imagesAt transform (alpha1betaModes.m1091.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1091).kinds)) beta1betaModes.m372.bad addresses=true := by
  rw [←SignedMode1x1091.physical,←SignedMode3x372.physical,←locations_actual]
  apply ExceptionBlocks.images_mapped SignedMode1x1091.values SignedMode3x372.values locations (by decide +kernel)
  have equal : image=(fun v => transform (Transfer.reversedWord (stencil GateBits.models[1]! 1091).kinds v)) := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x372
