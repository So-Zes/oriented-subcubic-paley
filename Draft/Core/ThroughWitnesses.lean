import Draft.Core.ThroughMaskIndex
import Draft.Core.ThroughWitness0
import Draft.Core.ThroughWitness1
import Draft.Core.ThroughWitness2
import Draft.Core.ThroughWitness3
import Draft.Core.ThroughWitness4
import Draft.Core.ThroughWitness5
import Draft.Core.ThroughWitness6
import Draft.Core.ThroughWitness7
import Draft.Core.ThroughWitness8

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
