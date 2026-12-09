module

public import Draft.Parts.Tables.Interface
public import Draft.Parts.Kernel.Bridge
public import Draft.Parts.Tables.U_Ladder8
public import Draft.Parts.Tables.U_Theta10a
public import Draft.Parts.Tables.U_Theta10b
public import Draft.Parts.Tables.U_K4K33
public import Draft.Parts.Tables.U_K4Cube
public import Draft.Parts.Tables.U_K33Cube
public import Draft.Parts.Tables.U_CubeCube
public import Draft.Parts.Tables.U_FourK4_0
public import Draft.Parts.Tables.U_FourK4_1
public import Draft.Parts.Tables.U_FourK4_2
public import Draft.Parts.Tables.U_FourK4_3
public import Draft.Parts.Tables.U_FourK4_4
public import Draft.Parts.Tables.U_FourK4_5
public import Draft.Parts.Tables.U_FourK4_6
public import Draft.Parts.Tables.U_FourK4_7

@[expose] public section

/-!
# The base graphs and the three-sums

The statements of `Parts.Tables.Interface` from the bit-sliced tables, through the transfer of `Bridge`.
-/
namespace Seven.Tables
open Seven.Slice

theorem universal_of {n : ℕ} {E : List (ℕ × ℕ)} (U : Slice.Universal E) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    Universal n E := fun _ _ o inj cov => maps_of_universal U o inj hE cov

theorem mUniversal : MUniversal := universal_of U_Ladder8.universal (by decide)

theorem theta10Universal : Theta10Universal :=
  ⟨universal_of U_Theta10a.universal (by decide), universal_of U_Theta10b.universal (by decide)⟩

theorem fourK4Universal : ∀ E ∈ edgesFourK4, Universal 10 E := by
  intro E hE
  rcases List.mem_cons.1 hE with rfl | hE
  · exact universal_of U_FourK4_0.universal (by decide)
  rcases List.mem_cons.1 hE with rfl | hE
  · exact universal_of U_FourK4_1.universal (by decide)
  rcases List.mem_cons.1 hE with rfl | hE
  · exact universal_of U_FourK4_2.universal (by decide)
  rcases List.mem_cons.1 hE with rfl | hE
  · exact universal_of U_FourK4_3.universal (by decide)
  rcases List.mem_cons.1 hE with rfl | hE
  · exact universal_of U_FourK4_4.universal (by decide)
  rcases List.mem_cons.1 hE with rfl | hE
  · exact universal_of U_FourK4_5.universal (by decide)
  rcases List.mem_cons.1 hE with rfl | hE
  · exact universal_of U_FourK4_6.universal (by decide)
  rcases List.mem_cons.1 hE with rfl | hE
  · exact universal_of U_FourK4_7.universal (by decide)
  simp at hE

theorem threeSumUniversal : ThreeSumUniversal :=
  ⟨universal_of U_K4K33.universal (by decide), universal_of U_K4Cube.universal (by decide),
    universal_of U_K33Cube.universal (by decide), universal_of U_CubeCube.universal (by decide), fourK4Universal⟩

end Seven.Tables
