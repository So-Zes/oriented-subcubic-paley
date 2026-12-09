module

public import Draft.Core.ThroughNumericSound
public import Draft.Core.ThroughShapes
public import Draft.Core.ThroughNumericRows6_0
public import Draft.Core.ThroughNumericRows6_1
public import Draft.Core.ThroughNumericRows6_2
public import Draft.Core.ThroughNumericRows6_3
public import Draft.Core.ThroughNumericRows6_4
public import Draft.Core.ThroughNumericRows6_5
public import Draft.Core.ThroughNumericRows6_6
public import Draft.Core.ThroughNumericRows6_7
public import Draft.Core.ThroughNumericRows6_8
public import Draft.Core.ThroughNumericRows6_9

@[expose] public section

namespace Seven.Through.Frame
open PairTable

theorem shape6_sound (sound : ∀ j < 1213, ∃ w : TwoSites.Witness, w.fits (keys j) = true)
    (ms : List Edge) (sub : ms.Sublist shape6) (size : ms.length ≤ 3)
    (distinct : (ends ms).Nodup) (ns : List (Fin 6)) (nd : ns.Nodup) (len : ns.length = (ends ms).length) :
    ¬ Girth5 (frame shape6 ms ns).toFinset ∨ ¬ NoSharedPentagon (frame shape6 ms ns).toFinset := by
  obtain ⟨j,bound,at_j⟩ := List.mem_iff_getElem.1 (mem_rows sub size)
  have length_eq : (rows shape6).length = 299 := by decide +kernel
  have lookup : (rows shape6)[j]? = some ms :=
    (List.getElem?_eq_getElem bound).trans (congrArg some at_j)
  rw [length_eq] at bound
  have groups : j/32 < 10 := by omega
  interval_cases h : j/32
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 0+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows6_0.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape6 ((rows shape6)[0+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows6_0.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 32+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows6_1.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape6 ((rows shape6)[32+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows6_1.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 64+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows6_2.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape6 ((rows shape6)[64+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows6_2.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 96+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows6_3.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape6 ((rows shape6)[96+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows6_3.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 128+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows6_4.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape6 ((rows shape6)[128+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows6_4.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 160+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows6_5.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape6 ((rows shape6)[160+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows6_5.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 192+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows6_6.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape6 ((rows shape6)[192+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows6_6.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 224+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows6_7.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape6 ((rows shape6)[224+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows6_7.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 256+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows6_8.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape6 ((rows shape6)[256+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows6_8.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 11 := ⟨j%32,by omega⟩
    have eqn : 288+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows6_9.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape6 ((rows shape6)[288+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows6_9.entries[d.val]?.getD default).sound sound distinct nd len pass

end Seven.Through.Frame
