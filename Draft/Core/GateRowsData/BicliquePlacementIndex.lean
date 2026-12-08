import Draft.Core.GateG1Codes
import Draft.Core.GateRowsData.K33_0RenamedG1
import Draft.Core.GateRowsData.K33_0Screen
import Draft.Core.GateRowsData.K33_0Traces0
import Draft.Core.GateRowsData.K33_0Traces1
import Draft.Core.GateRowsData.K33_0Traces2
import Draft.Core.GateRowsData.K33_0Traces3
import Draft.Core.GateRowsData.K33_0Traces4
import Draft.Core.GateRowsData.K33_0Traces5
import Draft.Core.GateRowsData.K33_0Traces6
import Draft.Core.GateRowsData.K33_0Traces7
import Draft.Core.GateRowsData.K33_0Traces8
import Draft.Core.GateRowsData.K33_0Traces9
import Draft.Core.GateRowsData.K33_0Traces10
import Draft.Core.GateRowsData.K33_0Traces11
import Draft.Core.GateRowsData.K33_0Traces12
import Draft.Core.GateRowsData.K33_0Traces13
import Draft.Core.GateRowsData.K33_0Traces14
import Draft.Core.GateRowsData.K33_0Traces15
import Draft.Core.GateRowsData.K33_0Traces16
import Draft.Core.GateRowsData.K33_0Traces17
import Draft.Core.GateRowsData.K33_0Traces18
import Draft.Core.GateRowsData.K33_0Traces19
import Draft.Core.GateRowsData.K33_0Traces20
import Draft.Core.GateRowsData.K33_0Traces21
import Draft.Core.GateRowsData.K33_0Traces22
import Draft.Core.GateRowsData.K33_0Traces23
import Draft.Core.GateRowsData.K33_0Traces24
import Draft.Core.GateRowsData.K33_0Traces25
import Draft.Core.GateRowsData.K33_0Traces26
import Draft.Core.GateRowsData.K33_0Traces27
import Draft.Core.GateRowsData.K33_0Traces28
import Draft.Core.GateRowsData.K33_0Traces29
import Draft.Core.GateRowsData.K33_0Traces30
import Draft.Core.GateRowsData.K33_0Traces31
import Draft.Core.GateRowsData.K33_0Traces32
import Draft.Core.GateRowsData.K33_0Traces33
import Draft.Core.GateRowsData.K33_0Traces34
import Draft.Core.GateRowsData.K33_1Screen
import Draft.Core.GateRowsData.K33_1Traces0
import Draft.Core.GateRowsData.K33_1Traces1
import Draft.Core.GateRowsData.K33_1Traces2
import Draft.Core.GateRowsData.K33_1Traces3
import Draft.Core.GateRowsData.K33_1Traces4
import Draft.Core.GateRowsData.K33_1Traces5
import Draft.Core.GateRowsData.K33_1Traces6
import Draft.Core.GateRowsData.K33_1Traces7
import Draft.Core.GateRowsData.K33_1Traces8
import Draft.Core.GateRowsData.K33_1Traces9
import Draft.Core.GateRowsData.K33_1Traces10
import Draft.Core.GateRowsData.K33_1Traces11
import Draft.Core.GateRowsData.K33_1Traces12
import Draft.Core.GateRowsData.K33_1Traces13
import Draft.Core.GateRowsData.K33_1Traces14
import Draft.Core.GateRowsData.K33_1Traces15
import Draft.Core.GateRowsData.K33_1Traces16
import Draft.Core.GateRowsData.K33_1Traces17
import Draft.Core.GateRowsData.K33_1Traces18
import Draft.Core.GateRowsData.K33_1Traces19
import Draft.Core.GateRowsData.K33_1Traces20
import Draft.Core.GateRowsData.K33_1Traces21
import Draft.Core.GateRowsData.K33_1Traces22
import Draft.Core.GateRowsData.K33_1Traces23
import Draft.Core.GateRowsData.K33_1Traces24
import Draft.Core.GateRowsData.K33_1Traces25

/-! # The surviving ternary words of the two directed bicliques -/

namespace Seven.GateSheet.K33_0FrameTables

open GateModeBits

def codes : List Nat :=
  K33_0Traces0.codes ++
  K33_0Traces1.codes ++
  K33_0Traces2.codes ++
  K33_0Traces3.codes ++
  K33_0Traces4.codes ++
  K33_0Traces5.codes ++
  K33_0Traces6.codes ++
  K33_0Traces7.codes ++
  K33_0Traces8.codes ++
  K33_0Traces9.codes ++
  K33_0Traces10.codes ++
  K33_0Traces11.codes ++
  K33_0Traces12.codes ++
  K33_0Traces13.codes ++
  K33_0Traces14.codes ++
  K33_0Traces15.codes ++
  K33_0Traces16.codes ++
  K33_0Traces17.codes ++
  K33_0Traces18.codes ++
  K33_0Traces19.codes ++
  K33_0Traces20.codes ++
  K33_0Traces21.codes ++
  K33_0Traces22.codes ++
  K33_0Traces23.codes ++
  K33_0Traces24.codes ++
  K33_0Traces25.codes ++
  K33_0Traces26.codes ++
  K33_0Traces27.codes ++
  K33_0Traces28.codes ++
  K33_0Traces29.codes ++
  K33_0Traces30.codes ++
  K33_0Traces31.codes ++
  K33_0Traces32.codes ++
  K33_0Traces33.codes ++
  K33_0Traces34.codes

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem screened : records (GateG1.codes 8 ++ (codes ++ K33_0RenamedG1.codes)) = records K33_0Screen.rows :=
  by decide +kernel

end Seven.GateSheet.K33_0FrameTables

namespace Seven.GateSheet.K33_1FrameTables

open GateModeBits

def codes : List Nat :=
  K33_1Traces0.codes ++
  K33_1Traces1.codes ++
  K33_1Traces2.codes ++
  K33_1Traces3.codes ++
  K33_1Traces4.codes ++
  K33_1Traces5.codes ++
  K33_1Traces6.codes ++
  K33_1Traces7.codes ++
  K33_1Traces8.codes ++
  K33_1Traces9.codes ++
  K33_1Traces10.codes ++
  K33_1Traces11.codes ++
  K33_1Traces12.codes ++
  K33_1Traces13.codes ++
  K33_1Traces14.codes ++
  K33_1Traces15.codes ++
  K33_1Traces16.codes ++
  K33_1Traces17.codes ++
  K33_1Traces18.codes ++
  K33_1Traces19.codes ++
  K33_1Traces20.codes ++
  K33_1Traces21.codes ++
  K33_1Traces22.codes ++
  K33_1Traces23.codes ++
  K33_1Traces24.codes ++
  K33_1Traces25.codes

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem screened : records (GateG1.codes 9 ++ codes) = records K33_1Screen.rows :=
  by decide +kernel

end Seven.GateSheet.K33_1FrameTables
