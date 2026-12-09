module

public import Draft.Core.GateRowsData.WideTransfer3x3008Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3008Windows1
public import Draft.Core.GateRowsData.WideTransfer3x3008Windows2

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3008

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x2574.values SignedMode3x3008.values locations 0 2553=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1280) (m:=1273) (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=640) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) w256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512))) (ExceptionBlocks.window_join (start:=640) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) w640 w768) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=256) w896 (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) w1024 w1152)))) (ExceptionBlocks.window_join (start:=1280) (n:=640) (m:=633) (ExceptionBlocks.window_join (start:=1280) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=256) w1536 (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) w1664 w1792))) (ExceptionBlocks.window_join (start:=1920) (n:=256) (m:=377) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=128) w1920 w2048) (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=249) w2176 (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=121) w2304 w2432)))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m2574.bad beta1betaModes.m3008.bad addresses=true := by
  rw [←SignedMode3x2574.physical,←SignedMode3x3008.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x2574.values SignedMode3x3008.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3008
