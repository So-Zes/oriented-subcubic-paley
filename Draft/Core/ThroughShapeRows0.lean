module

public import Draft.Core.ThroughNumericSound
public import Draft.Core.ThroughShapes
public import Draft.Core.ThroughNumericRows0_0
public import Draft.Core.ThroughNumericRows0_1

@[expose] public section

namespace Seven.Through.Frame
open PairTable

theorem shape0_sound (sound : ∀ j < 1213, ∃ w : TwoSites.Witness, w.fits (keys j) = true)
    (ms : List Edge) (sub : ms.Sublist shape0) (size : ms.length ≤ 3)
    (distinct : (ends ms).Nodup) (ns : List (Fin 6)) (nd : ns.Nodup) (len : ns.length = (ends ms).length) :
    ¬ Girth5 (frame shape0 ms ns).toFinset ∨ ¬ NoSharedPentagon (frame shape0 ms ns).toFinset := by
  obtain ⟨j,bound,at_j⟩ := List.mem_iff_getElem.1 (mem_rows sub size)
  have length_eq : (rows shape0).length = 42 := by decide +kernel
  have lookup : (rows shape0)[j]? = some ms :=
    (List.getElem?_eq_getElem bound).trans (congrArg some at_j)
  rw [length_eq] at bound
  have groups : j/32 < 2 := by omega
  interval_cases h : j/32
  · let d : Fin 32 := ⟨j%32,by omega⟩
    have eqn : 0+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows0_0.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape0 ((rows shape0)[0+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows0_0.entries[d.val]?.getD default).sound sound distinct nd len pass
  · let d : Fin 10 := ⟨j%32,by omega⟩
    have eqn : 32+d.val = j := by dsimp [d]; omega
    have pass := Numeric.Rows0_1.checked d
    simp only [Numeric.rows_eq] at pass
    change (Numeric.Certificate.check _ keys 1213 shape0 ((rows shape0)[32+d.val]?.getD [])) = true at pass
    rw [eqn,lookup] at pass
    exact (Numeric.Rows0_1.entries[d.val]?.getD default).sound sound distinct nd len pass

end Seven.Through.Frame
