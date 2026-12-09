module

public import Draft.Core.GateRowsData.K33_0Traces28
public import Draft.Core.GateRowsData.BicliqueRectangle271
public import Draft.Core.GateRowsData.BicliqueRectangle281
public import Draft.Core.GateRowsData.BicliqueRectangle290
public import Draft.Core.GateRowsData.BicliqueRectangle300
public import Draft.Core.GateRowsData.BicliqueRectangle304
public import Draft.Core.GateRowsData.BicliqueRectangle310
public import Draft.Core.GateRowsData.BicliqueRectangle470
public import Draft.Core.GateRowsData.BicliqueRectangle477
public import Draft.Core.GateRowsData.BicliqueRectangle732
public import Draft.Core.GateRowsData.BicliqueRectangle854
public import Draft.Core.GateRowsData.BicliqueRectangle1142
public import Draft.Core.GateRowsData.BicliqueRectangle1183
public import Draft.Core.GateRowsData.BicliqueRectangle1279
public import Draft.Core.GateRowsData.BicliqueRectangle1295
public import Draft.Core.GateRowsData.BicliqueRectangle1322
public import Draft.Core.GateRowsData.BicliqueRectangle1340
public import Draft.Core.GateRowsData.BicliqueRectangle1343
public import Draft.Core.GateRowsData.BicliqueRectangle1582
public import Draft.Core.GateRowsData.BicliqueRectangle1819
public import Draft.Core.GateRowsData.BicliqueRectangle1937
public import Draft.Core.GateRowsData.BicliqueRectangle2378
public import Draft.Core.GateRowsData.BicliqueRectangle2380
public import Draft.Core.GateRowsData.BicliqueRectangle2418
public import Draft.Core.GateRowsData.BicliqueRectangle2517
public import Draft.Core.GateRowsData.BicliqueRectangle2518
public import Draft.Core.GateRowsData.BicliqueRectangle2563
public import Draft.Core.GateRowsData.BicliqueRectangle2564
public import Draft.Core.GateRowsData.BicliqueRectangle2565
public import Draft.Core.GateRowsData.BicliqueRectangle2608
public import Draft.Core.GateRowsData.BicliqueRectangle2619
public import Draft.Core.GateRowsData.BicliqueRectangle2657
public import Draft.Core.GateRowsData.BicliqueRectangle2664
public import Draft.Core.GateRowsData.BicliqueRectangle2665
public import Draft.Core.GateRowsData.BicliqueRectangle2666
public import Draft.Core.GateRowsData.BicliqueRectangle2668
public import Draft.Core.GateRowsData.BicliqueRectangle2669
public import Draft.Core.GateRowsData.BicliqueRectangle2687
public import Draft.Core.GateRowsData.BicliqueRectangle2689
public import Draft.Core.GateRowsData.BicliqueRectangle2719
public import Draft.Core.GateRowsData.BicliqueRectangle2846
public import Draft.Core.GateRowsData.BicliqueRectangle2855
public import Draft.Core.GateRowsData.BicliqueRectangle2945
public import Draft.Core.GateRowsData.BicliqueRectangle2946
public import Draft.Core.GateRowsData.BicliqueRectangle2948

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels28

open K33_0Traces28 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r011203420,GateStar.Bank.r012300214,GateStar.Bank.r002130124,GateStar.Bank.r014032211,GateStar.Bank.r001132421,GateStar.Bank.r001131422,GateStar.Bank.r035453441,GateStar.Bank.r035543441,GateStar.Bank.r034354541,GateStar.Bank.r044344514,GateStar.Bank.r001231124,GateStar.Bank.r034344551,GateStar.Bank.r001131224,GateStar.Bank.r035443451,GateStar.Bank.r011302124,GateStar.Bank.r011023241,GateStar.Bank.r001231421,GateStar.Bank.r035443541,GateStar.Bank.r011302214,GateStar.Bank.r001132124,GateStar.Bank.r011301250,GateStar.Bank.r001131521,GateStar.Bank.r035443442,GateStar.Bank.r034344542,GateStar.Bank.r001131125,GateStar.Bank.r002232520,GateStar.Bank.r035353552,GateStar.Bank.r055333525,GateStar.Bank.r035353552,GateStar.Bank.r035533552,GateStar.Bank.r123030211,GateStar.Bank.r123030112,GateStar.Bank.r123030121,GateStar.Bank.r034503445,GateStar.Bank.r035350444,GateStar.Bank.r123030211,GateStar.Bank.r013312111,GateStar.Bank.r011203132,GateStar.Bank.r055303444,GateStar.Bank.r011103232,GateStar.Bank.r034503454,GateStar.Bank.r123030112,GateStar.Bank.r011203132,GateStar.Bank.r034540454,GateStar.Bank.r034540445,GateStar.Bank.r034540544,GateStar.Bank.r035440454,GateStar.Bank.r035450444,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels28
