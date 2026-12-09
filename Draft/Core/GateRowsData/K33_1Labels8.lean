module

public import Draft.Core.GateRowsData.K33_1Traces8
public import Draft.Core.GateRowsData.BicliqueRectangle64
public import Draft.Core.GateRowsData.BicliqueRectangle254
public import Draft.Core.GateRowsData.BicliqueRectangle325
public import Draft.Core.GateRowsData.BicliqueRectangle409
public import Draft.Core.GateRowsData.BicliqueRectangle1000
public import Draft.Core.GateRowsData.BicliqueRectangle1001
public import Draft.Core.GateRowsData.BicliqueRectangle1003
public import Draft.Core.GateRowsData.BicliqueRectangle1005
public import Draft.Core.GateRowsData.BicliqueRectangle1141
public import Draft.Core.GateRowsData.BicliqueRectangle1235
public import Draft.Core.GateRowsData.BicliqueRectangle1243
public import Draft.Core.GateRowsData.BicliqueRectangle1271
public import Draft.Core.GateRowsData.BicliqueRectangle1289
public import Draft.Core.GateRowsData.BicliqueRectangle1504
public import Draft.Core.GateRowsData.BicliqueRectangle1515
public import Draft.Core.GateRowsData.BicliqueRectangle1733
public import Draft.Core.GateRowsData.BicliqueRectangle1735
public import Draft.Core.GateRowsData.BicliqueRectangle1736
public import Draft.Core.GateRowsData.BicliqueRectangle1738
public import Draft.Core.GateRowsData.BicliqueRectangle1740
public import Draft.Core.GateRowsData.BicliqueRectangle1742
public import Draft.Core.GateRowsData.BicliqueRectangle1783
public import Draft.Core.GateRowsData.BicliqueRectangle1849
public import Draft.Core.GateRowsData.BicliqueRectangle1851
public import Draft.Core.GateRowsData.BicliqueRectangle1870
public import Draft.Core.GateRowsData.BicliqueRectangle1872
public import Draft.Core.GateRowsData.BicliqueRectangle1881
public import Draft.Core.GateRowsData.BicliqueRectangle1884
public import Draft.Core.GateRowsData.BicliqueRectangle1910
public import Draft.Core.GateRowsData.BicliqueRectangle1918
public import Draft.Core.GateRowsData.BicliqueRectangle1920
public import Draft.Core.GateRowsData.BicliqueRectangle1923
public import Draft.Core.GateRowsData.BicliqueRectangle2006
public import Draft.Core.GateRowsData.BicliqueRectangle2035
public import Draft.Core.GateRowsData.BicliqueRectangle2047
public import Draft.Core.GateRowsData.BicliqueRectangle2048
public import Draft.Core.GateRowsData.BicliqueRectangle2180
public import Draft.Core.GateRowsData.BicliqueRectangle2333
public import Draft.Core.GateRowsData.BicliqueRectangle2353
public import Draft.Core.GateRowsData.BicliqueRectangle2576
public import Draft.Core.GateRowsData.BicliqueRectangle2903
public import Draft.Core.GateRowsData.BicliqueRectangle3343

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels8

open K33_1Traces8 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r013134111,GateStar.Bank.r013134211,GateStar.Bank.r013134121,GateStar.Bank.r013134202,GateStar.Bank.r013134112,GateStar.Bank.r013134022,GateStar.Bank.r034113111,GateStar.Bank.r013404445,GateStar.Bank.r034213111,GateStar.Bank.r013134111,GateStar.Bank.r013134211,GateStar.Bank.r011113134,GateStar.Bank.r014404444,GateStar.Bank.r014443405,GateStar.Bank.r013234111,GateStar.Bank.r011113234,GateStar.Bank.r013404544,GateStar.Bank.r012043231,GateStar.Bank.r013134121,GateStar.Bank.r014443405,GateStar.Bank.r012031243,GateStar.Bank.r013345504,GateStar.Bank.r013344505,GateStar.Bank.r014503345,GateStar.Bank.r023134111,GateStar.Bank.r001134223,GateStar.Bank.r011203324,GateStar.Bank.r001123234,GateStar.Bank.r013503445,GateStar.Bank.r013504444,GateStar.Bank.r013443505,GateStar.Bank.r023134111,GateStar.Bank.r011134123,GateStar.Bank.r011023234,GateStar.Bank.r013503544,GateStar.Bank.r001143232,GateStar.Bank.r001134223,GateStar.Bank.r014313535,GateStar.Bank.r004134111,GateStar.Bank.r004134211,GateStar.Bank.r004134121,GateStar.Bank.r345303115,GateStar.Bank.r004134112,GateStar.Bank.r001023424,GateStar.Bank.r013404111,GateStar.Bank.r013404121,GateStar.Bank.r035113444,GateStar.Bank.r114033444,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels8
