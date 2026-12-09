module

public import Draft.Core.ThetaCodes
public import Draft.Core.ThetaFiveMasks

@[expose] public section

/-! Identify the four exceptional signed orientations by their selected strategy. -/

namespace Seven.Theta.FiveMasks

def simpleIndex (i : Fin 222) : Bool := !(i == 38 || i == 144 || i == 168 || i == 210)

private theorem signs0 : ∀ t u : Fin 32, exceptional 0 t u = true ∨
    simpleIndex (selected 0 t u) = true := by decide +kernel

private theorem signs1 : ∀ t u : Fin 32, exceptional 1 t u = true ∨
    simpleIndex (selected 1 t u) = true := by decide +kernel

private theorem signs2 : ∀ t u : Fin 32, exceptional 2 t u = true ∨
    simpleIndex (selected 2 t u) = true := by decide +kernel

private theorem signs3 : ∀ t u : Fin 32, exceptional 3 t u = true ∨
    simpleIndex (selected 3 t u) = true := by decide +kernel

private theorem signs4 : ∀ t u : Fin 32, exceptional 4 t u = true ∨
    simpleIndex (selected 4 t u) = true := by decide +kernel

private theorem signs5 : ∀ t u : Fin 32, exceptional 5 t u = true ∨
    simpleIndex (selected 5 t u) = true := by decide +kernel

private theorem signs6 : ∀ t u : Fin 32, exceptional 6 t u = true ∨
    simpleIndex (selected 6 t u) = true := by decide +kernel

private theorem signs7 : ∀ t u : Fin 32, exceptional 7 t u = true ∨
    simpleIndex (selected 7 t u) = true := by decide +kernel

theorem regularIndex (s : Fin 8) (t u : Fin 32) :
    exceptional s t u = true ∨ simpleIndex (selected s t u) = true := by
  fin_cases s
  · exact signs0 t u
  · exact signs1 t u
  · exact signs2 t u
  · exact signs3 t u
  · exact signs4 t u
  · exact signs5 t u
  · exact signs6 t u
  · exact signs7 t u

end Seven.Theta.FiveMasks
