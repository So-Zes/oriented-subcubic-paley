module

public import Draft.Core.GateG1Codes
public import Draft.Core.GateRowsData.K33_0RenamedG1
public import Draft.Core.GateRowsData.K33_0Screen
public import Draft.Core.GateRowsData.K33_0Traces0
public import Draft.Core.GateRowsData.K33_0Traces1
public import Draft.Core.GateRowsData.K33_0Traces2
public import Draft.Core.GateRowsData.K33_0Traces3
public import Draft.Core.GateRowsData.K33_0Traces4
public import Draft.Core.GateRowsData.K33_0Traces5
public import Draft.Core.GateRowsData.K33_0Traces6
public import Draft.Core.GateRowsData.K33_0Traces7
public import Draft.Core.GateRowsData.K33_0Traces8
public import Draft.Core.GateRowsData.K33_0Traces9
public import Draft.Core.GateRowsData.K33_0Traces10
public import Draft.Core.GateRowsData.K33_0Traces11
public import Draft.Core.GateRowsData.K33_0Traces12
public import Draft.Core.GateRowsData.K33_0Traces13
public import Draft.Core.GateRowsData.K33_0Traces14
public import Draft.Core.GateRowsData.K33_0Traces15
public import Draft.Core.GateRowsData.K33_0Traces16
public import Draft.Core.GateRowsData.K33_0Traces17
public import Draft.Core.GateRowsData.K33_0Traces18
public import Draft.Core.GateRowsData.K33_0Traces19
public import Draft.Core.GateRowsData.K33_0Traces20
public import Draft.Core.GateRowsData.K33_0Traces21
public import Draft.Core.GateRowsData.K33_0Traces22
public import Draft.Core.GateRowsData.K33_0Traces23
public import Draft.Core.GateRowsData.K33_0Traces24
public import Draft.Core.GateRowsData.K33_0Traces25
public import Draft.Core.GateRowsData.K33_0Traces26
public import Draft.Core.GateRowsData.K33_0Traces27
public import Draft.Core.GateRowsData.K33_0Traces28
public import Draft.Core.GateRowsData.K33_0Traces29
public import Draft.Core.GateRowsData.K33_0Traces30
public import Draft.Core.GateRowsData.K33_0Traces31
public import Draft.Core.GateRowsData.K33_0Traces32
public import Draft.Core.GateRowsData.K33_0Traces33
public import Draft.Core.GateRowsData.K33_0Traces34
public import Draft.Core.GateRowsData.K33_1Screen
public import Draft.Core.GateRowsData.K33_1Traces0
public import Draft.Core.GateRowsData.K33_1Traces1
public import Draft.Core.GateRowsData.K33_1Traces2
public import Draft.Core.GateRowsData.K33_1Traces3
public import Draft.Core.GateRowsData.K33_1Traces4
public import Draft.Core.GateRowsData.K33_1Traces5
public import Draft.Core.GateRowsData.K33_1Traces6
public import Draft.Core.GateRowsData.K33_1Traces7
public import Draft.Core.GateRowsData.K33_1Traces8
public import Draft.Core.GateRowsData.K33_1Traces9
public import Draft.Core.GateRowsData.K33_1Traces10
public import Draft.Core.GateRowsData.K33_1Traces11
public import Draft.Core.GateRowsData.K33_1Traces12
public import Draft.Core.GateRowsData.K33_1Traces13
public import Draft.Core.GateRowsData.K33_1Traces14
public import Draft.Core.GateRowsData.K33_1Traces15
public import Draft.Core.GateRowsData.K33_1Traces16
public import Draft.Core.GateRowsData.K33_1Traces17
public import Draft.Core.GateRowsData.K33_1Traces18
public import Draft.Core.GateRowsData.K33_1Traces19
public import Draft.Core.GateRowsData.K33_1Traces20
public import Draft.Core.GateRowsData.K33_1Traces21
public import Draft.Core.GateRowsData.K33_1Traces22
public import Draft.Core.GateRowsData.K33_1Traces23
public import Draft.Core.GateRowsData.K33_1Traces24
public import Draft.Core.GateRowsData.K33_1Traces25

@[expose] public section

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
