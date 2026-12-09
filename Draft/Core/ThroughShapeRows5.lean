module

public import Draft.Core.ThroughNumericSound
public import Draft.Core.ThroughShapes
public import Draft.Core.ThroughNumericRows5_0
public import Draft.Core.ThroughNumericRows5_1
public import Draft.Core.ThroughNumericRows5_2
public import Draft.Core.ThroughNumericRows5_3
public import Draft.Core.ThroughNumericRows5_4
public import Draft.Core.ThroughNumericRows5_5
public import Draft.Core.ThroughNumericRows5_6
public import Draft.Core.ThroughNumericRows5_7
public import Draft.Core.ThroughNumericRows5_8
public import Draft.Core.ThroughNumericRows5_9

@[expose] public section

namespace Seven.Through.Frame
open PairTable

theorem shape5_sound (sound : ∀ j < 1213, ∃ w : TwoSites.Witness, w.fits (keys j) = true)
    (ms : List Edge) (sub : ms.Sublist shape5) (size : ms.length ≤ 3)
    (distinct : (ends ms).Nodup) (ns : List (Fin 6)) (nd : ns.Nodup) (len : ns.length = (ends ms).length) :
    ¬ Girth5 (frame shape5 ms ns).toFinset ∨ ¬ NoSharedPentagon (frame shape5 ms ns).toFinset := by
  obtain ⟨j,bound,at_j⟩ := List.mem_iff_getElem.1 (mem_rows sub size)
  have length_eq : (rows shape5).length = 299 := by decide +kernel
  have lookup : (rows shape5)[j]? = some ms :=
    (List.getElem?_eq_getElem bound).trans (congrArg some at_j)
  rw [length_eq] at bound
  have groups : j/32 < 10 := by omega
  interval_cases h : j/32
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 0+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows5_0.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape5 ((rows shape5)[0+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows5_0.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 32+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows5_1.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape5 ((rows shape5)[32+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows5_1.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 64+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows5_2.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape5 ((rows shape5)[64+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows5_2.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 96+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows5_3.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape5 ((rows shape5)[96+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows5_3.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 128+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows5_4.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape5 ((rows shape5)[128+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows5_4.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 160+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows5_5.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape5 ((rows shape5)[160+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows5_5.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 192+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows5_6.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape5 ((rows shape5)[192+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows5_6.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 224+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows5_7.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape5 ((rows shape5)[224+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows5_7.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 256+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows5_8.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape5 ((rows shape5)[256+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows5_8.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 11 := ⟨j%32,by omega⟩
    have eqn : 288+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows5_9.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape5 ((rows shape5)[288+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows5_9.entries[d.val]?.getD default).sound sound distinct nd len pass

end Seven.Through.Frame
