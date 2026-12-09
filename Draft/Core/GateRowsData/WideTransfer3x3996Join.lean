module

public import Draft.Core.GateRowsData.WideTransfer3x3996Windows0
public import Draft.Core.GateRowsData.WideTransfer3x3996Windows1
public import Draft.Core.GateRowsData.WideTransfer3x3996Windows2

@[expose] public section

/-! # Supplying the original gate with its complete ordered exceptional set -/

namespace Seven.GateSheet.WideTransfer3x3996

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem whole : ExceptionBlocks.window image SignedMode3x3484.values SignedMode3x3996.values locations 0 2472=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1280) (m:=1192) (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=640) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) w0 w128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) w256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) w384 w512))) (ExceptionBlocks.window_join (start:=640) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) w640 w768) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=256) w896 (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) w1024 w1152)))) (ExceptionBlocks.window_join (start:=1280) (n:=640) (m:=552) (ExceptionBlocks.window_join (start:=1280) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) w1280 w1408) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=256) w1536 (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) w1664 w1792))) (ExceptionBlocks.window_join (start:=1920) (n:=256) (m:=296) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=128) w1920 w2048) (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=168) w2176 (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=40) w2304 w2432)))))

theorem checked : Transfer.imagesAt transform beta1betaModes.m3484.bad beta1betaModes.m3996.bad addresses=true := by
  rw [←SignedMode3x3484.physical,←SignedMode3x3996.physical,←locations_actual]
  apply ExceptionBlocks.images SignedMode3x3484.values SignedMode3x3996.values locations (by decide +kernel)
  have equal : image=transform := funext actual
  rw [←equal]
  exact whole

end Seven.GateSheet.WideTransfer3x3996
