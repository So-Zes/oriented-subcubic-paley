module

public import Draft.Core.ThroughMaskIndex
public import Draft.Core.ThroughWitness0
public import Draft.Core.ThroughWitness1
public import Draft.Core.ThroughWitness2
public import Draft.Core.ThroughWitness3
public import Draft.Core.ThroughWitness4
public import Draft.Core.ThroughWitness5
public import Draft.Core.ThroughWitness6
public import Draft.Core.ThroughWitness7
public import Draft.Core.ThroughWitness8

@[expose] public section

namespace Seven.Through.Frame

theorem keys_sound (j : ℕ) (hj : j < 1213) : ∃ w : TwoSites.Witness, w.fits (keys j) = true := by
  have bound : j / 140 < 9 := by omega
  interval_cases h : j / 140
  · let i : Fin 140 := ⟨j % 140,by omega⟩
    refine ⟨pool0[i.val]?.getD default,?_⟩
    simpa only [keys,h] using fits_key0 i
  · let i : Fin 140 := ⟨j % 140,by omega⟩
    refine ⟨pool1[i.val]?.getD default,?_⟩
    simpa only [keys,h] using fits_key1 i
  · let i : Fin 140 := ⟨j % 140,by omega⟩
    refine ⟨pool2[i.val]?.getD default,?_⟩
    simpa only [keys,h] using fits_key2 i
  · let i : Fin 140 := ⟨j % 140,by omega⟩
    refine ⟨pool3[i.val]?.getD default,?_⟩
    simpa only [keys,h] using fits_key3 i
  · let i : Fin 140 := ⟨j % 140,by omega⟩
    refine ⟨pool4[i.val]?.getD default,?_⟩
    simpa only [keys,h] using fits_key4 i
  · let i : Fin 140 := ⟨j % 140,by omega⟩
    refine ⟨pool5[i.val]?.getD default,?_⟩
    simpa only [keys,h] using fits_key5 i
  · let i : Fin 140 := ⟨j % 140,by omega⟩
    refine ⟨pool6[i.val]?.getD default,?_⟩
    simpa only [keys,h] using fits_key6 i
  · let i : Fin 140 := ⟨j % 140,by omega⟩
    refine ⟨pool7[i.val]?.getD default,?_⟩
    simpa only [keys,h] using fits_key7 i
  · let i : Fin 93 := ⟨j % 140,by omega⟩
    refine ⟨pool8[i.val]?.getD default,?_⟩
    simpa only [keys,h] using fits_key8 i

end Seven.Through.Frame
