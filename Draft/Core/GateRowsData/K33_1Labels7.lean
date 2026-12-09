module

public import Draft.Core.GateRowsData.K33_1Traces7
public import Draft.Core.GateRowsData.BicliqueRectangle274
public import Draft.Core.GateRowsData.BicliqueRectangle302
public import Draft.Core.GateRowsData.BicliqueRectangle478
public import Draft.Core.GateRowsData.BicliqueRectangle538
public import Draft.Core.GateRowsData.BicliqueRectangle662
public import Draft.Core.GateRowsData.BicliqueRectangle734
public import Draft.Core.GateRowsData.BicliqueRectangle760
public import Draft.Core.GateRowsData.BicliqueRectangle863
public import Draft.Core.GateRowsData.BicliqueRectangle867
public import Draft.Core.GateRowsData.BicliqueRectangle1325
public import Draft.Core.GateRowsData.BicliqueRectangle1354
public import Draft.Core.GateRowsData.BicliqueRectangle1417
public import Draft.Core.GateRowsData.BicliqueRectangle1588
public import Draft.Core.GateRowsData.BicliqueRectangle1592
public import Draft.Core.GateRowsData.BicliqueRectangle1607
public import Draft.Core.GateRowsData.BicliqueRectangle1638
public import Draft.Core.GateRowsData.BicliqueRectangle1639
public import Draft.Core.GateRowsData.BicliqueRectangle1644
public import Draft.Core.GateRowsData.BicliqueRectangle1646
public import Draft.Core.GateRowsData.BicliqueRectangle1805
public import Draft.Core.GateRowsData.BicliqueRectangle1810
public import Draft.Core.GateRowsData.BicliqueRectangle1821
public import Draft.Core.GateRowsData.BicliqueRectangle1822
public import Draft.Core.GateRowsData.BicliqueRectangle1823
public import Draft.Core.GateRowsData.BicliqueRectangle1850
public import Draft.Core.GateRowsData.BicliqueRectangle1898
public import Draft.Core.GateRowsData.BicliqueRectangle1904
public import Draft.Core.GateRowsData.BicliqueRectangle1905
public import Draft.Core.GateRowsData.BicliqueRectangle1909
public import Draft.Core.GateRowsData.BicliqueRectangle1911
public import Draft.Core.GateRowsData.BicliqueRectangle1931
public import Draft.Core.GateRowsData.BicliqueRectangle1996
public import Draft.Core.GateRowsData.BicliqueRectangle1997
public import Draft.Core.GateRowsData.BicliqueRectangle2000
public import Draft.Core.GateRowsData.BicliqueRectangle2029
public import Draft.Core.GateRowsData.BicliqueRectangle2095
public import Draft.Core.GateRowsData.BicliqueRectangle2098
public import Draft.Core.GateRowsData.BicliqueRectangle2100
public import Draft.Core.GateRowsData.BicliqueRectangle2362
public import Draft.Core.GateRowsData.BicliqueRectangle2581
public import Draft.Core.GateRowsData.BicliqueRectangle2583
public import Draft.Core.GateRowsData.BicliqueRectangle2584
public import Draft.Core.GateRowsData.BicliqueRectangle2610
public import Draft.Core.GateRowsData.BicliqueRectangle2798
public import Draft.Core.GateRowsData.BicliqueRectangle2801
public import Draft.Core.GateRowsData.BicliqueRectangle2847
public import Draft.Core.GateRowsData.BicliqueRectangle2920

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels7

open K33_1Traces7 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r011304124,GateStar.Bank.r013443415,GateStar.Bank.r012430420,GateStar.Bank.r001440232,GateStar.Bank.r035353141,GateStar.Bank.r001231441,GateStar.Bank.r055333114,GateStar.Bank.r035343151,GateStar.Bank.r045333151,GateStar.Bank.r002340241,GateStar.Bank.r013434514,GateStar.Bank.r013533514,GateStar.Bank.r013344514,GateStar.Bank.r013443514,GateStar.Bank.r012301450,GateStar.Bank.r012403510,GateStar.Bank.r012300451,GateStar.Bank.r034344124,GateStar.Bank.r035343124,GateStar.Bank.r013434325,GateStar.Bank.r012300415,GateStar.Bank.r002130145,GateStar.Bank.r012430510,GateStar.Bank.r012403501,GateStar.Bank.r002130541,GateStar.Bank.r001131541,GateStar.Bank.r045333124,GateStar.Bank.r002340151,GateStar.Bank.r011403511,GateStar.Bank.r002043151,GateStar.Bank.r011301415,GateStar.Bank.r001131145,GateStar.Bank.r013434523,GateStar.Bank.r035343142,GateStar.Bank.r123000154,GateStar.Bank.r013305445,GateStar.Bank.r013314111,GateStar.Bank.r013314121,GateStar.Bank.r014304544,GateStar.Bank.r015303445,GateStar.Bank.r013314112,GateStar.Bank.r014304553,GateStar.Bank.r013305544,GateStar.Bank.r014304544,GateStar.Bank.r014305543,GateStar.Bank.r015303544,GateStar.Bank.r015304543,GateStar.Bank.r014403535,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels7
