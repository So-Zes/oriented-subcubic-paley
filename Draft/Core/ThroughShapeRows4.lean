module

public import Draft.Core.ThroughNumericSound
public import Draft.Core.ThroughShapes
public import Draft.Core.ThroughNumericRows4_0
public import Draft.Core.ThroughNumericRows4_1
public import Draft.Core.ThroughNumericRows4_2
public import Draft.Core.ThroughNumericRows4_3
public import Draft.Core.ThroughNumericRows4_4

@[expose] public section

namespace Seven.Through.Frame
open PairTable

theorem shape4_sound (sound : ∀ j < 1213, ∃ w : TwoSites.Witness, w.fits (keys j) = true)
    (ms : List Edge) (sub : ms.Sublist shape4) (size : ms.length ≤ 3)
    (distinct : (ends ms).Nodup) (ns : List (Fin 6)) (nd : ns.Nodup) (len : ns.length = (ends ms).length) :
    ¬ Girth5 (frame shape4 ms ns).toFinset ∨ ¬ NoSharedPentagon (frame shape4 ms ns).toFinset := by
  obtain ⟨j,bound,at_j⟩ := List.mem_iff_getElem.1 (mem_rows sub size)
  have length_eq : (rows shape4).length = 130 := by decide +kernel
  have lookup : (rows shape4)[j]? = some ms :=
    (List.getElem?_eq_getElem bound).trans (congrArg some at_j)
  rw [length_eq] at bound
  have groups : j/32 < 5 := by omega
  interval_cases h : j/32
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 0+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows4_0.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape4 ((rows shape4)[0+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows4_0.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 32+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows4_1.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape4 ((rows shape4)[32+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows4_1.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 64+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows4_2.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape4 ((rows shape4)[64+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows4_2.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 96+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows4_3.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape4 ((rows shape4)[96+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows4_3.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 2 := ⟨j%32,by omega⟩
    have eqn : 128+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows4_4.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape4 ((rows shape4)[128+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows4_4.entries[d.val]?.getD default).sound sound distinct nd len pass

end Seven.Through.Frame
