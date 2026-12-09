module

public import Draft.Core.GateSparseChart
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan1
public import Draft.Core.GateRowsData.Sparsegamma0betaPlan3
public import Draft.Core.GateChunkCover
public import Draft.Core.GateRowsData.Compact2Level0Part1
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.Compact2Level0Part3
public import Draft.Core.GateRowsData.Compact2Level0Part4
public import Draft.Core.GateRowsData.Compact2Level0Part5
public import Draft.Core.GateRowsData.Compact2Level1Part1
public import Draft.Core.GateRowsData.Compact2Level1Part2
public import Draft.Core.GateRowsData.Compact2Level1Part4
public import Draft.Core.GateRowsData.Compact2Level1Part5
public import Draft.Core.GateRowsData.Compact2Level1Part6
public import Draft.Core.GateRowsData.Compact2Level1Part8
public import Draft.Core.GateSinglePlan
import all Init.Data.Array.Basic

@[expose] public section

/-! # Local elementary rows beyond the delivered G1 tables -/

namespace Seven.GateCore.gamma0betaCompactBank4

open GateBits GateTable

theorem row438 : (packedStencil 2 438).NamedBank := by
  have cert := CompactRows.cover2_438
  exact Stencil.NamedBank.empty cert

theorem row1554 : (packedStencil 2 1554).NamedBank := by
  have cert := CompactRows.cover2_1554
  exact Stencil.NamedBank.empty cert

theorem row1068 : (packedStencil 2 1068).NamedBank := by
  have cert := CompactRows.cover2_1068
  exact Stencil.NamedBank.empty cert

theorem row582 : (packedStencil 2 582).NamedBank := by
  have cert := CompactRows.cover2_582
  exact Stencil.NamedBank.empty cert

theorem row906 : (packedStencil 2 906).NamedBank := by
  have cert := CompactRows.cover2_906
  exact Stencil.NamedBank.empty cert

theorem row420 : (packedStencil 2 420).NamedBank := by
  have cert := CompactRows.cover2_420
  exact Stencil.NamedBank.empty cert

theorem row852 : (packedStencil 2 852).NamedBank := by
  have cert := CompactRows.cover2_852
  have equal : gamma0betaModes.m852.bad = Sparsegamma0betaPlan3.bad852 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan3.codes852 Sparsegamma0betaPlan3.d852
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan3.ok852

theorem row366 : (packedStencil 2 366).NamedBank := by
  have cert := CompactRows.cover2_366
  have equal : gamma0betaModes.m366.bad = Sparsegamma0betaPlan1.bad366 := by decide +kernel
  rw [equal] at cert
  exact SparsePlan.bank_of_chart cert Sparsegamma0betaPlan1.codes366 Sparsegamma0betaPlan1.d366
    (by decide +kernel) (by decide +kernel) Sparsegamma0betaPlan1.ok366

theorem row204 : (packedStencil 2 204).NamedBank := by
  have cert := CompactRows.cover2_204
  exact Stencil.NamedBank.empty cert

theorem row150 : (packedStencil 2 150).NamedBank := by
  have cert := CompactRows.cover2_150
  exact Stencil.NamedBank.empty cert

theorem row834 : (packedStencil 2 834).NamedBank := by
  have cert := CompactRows.cover2_834
  exact Stencil.NamedBank.empty cert

theorem row348 : (packedStencil 2 348).NamedBank := by
  have cert := CompactRows.cover2_348
  exact Stencil.NamedBank.empty cert

def codes : List ℕ := [438,1554,1068,582,906,420,852,366,204,150,834,348]

theorem covered : ∀ w ∈ codes, (packedStencil 2 w).NamedBank := by
  intro w member
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row438
  · exact row1554
  · exact row1068
  · exact row582
  · exact row906
  · exact row420
  · exact row852
  · exact row366
  · exact row204
  · exact row150
  · exact row834
  · exact row348

end Seven.GateCore.gamma0betaCompactBank4
