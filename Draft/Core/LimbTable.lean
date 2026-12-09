module

public import Draft.Core.LimbWordReading
public import Draft.Core.LimbWordIndex

@[expose] public section

/-! The complete checked library for every two-site limb. -/

namespace Seven.LimbMasks

def library : Library := by
  apply library_of_rows denseTable scatteredTable
  intro s
  rw [← check_words]
  fin_cases s
  · exact Words.checked0
  · exact Words.checked1
  · exact Words.checked2
  · exact Words.checked3
  · exact Words.checked4
  · exact Words.checked5
  · exact Words.checked6
  · exact Words.checked7
  · exact Words.checked8
  · exact Words.checked9
  · exact Words.checked10
  · exact Words.checked11
  · exact Words.checked12
  · exact Words.checked13
  · exact Words.checked14
  · exact Words.checked15
  · exact Words.checked16
  · exact Words.checked17
  · exact Words.checked18
  · exact Words.checked19
  · exact Words.checked20
  · exact Words.checked21
  · exact Words.checked22
  · exact Words.checked23
  · exact Words.checked24
  · exact Words.checked25
  · exact Words.checked26
  · exact Words.checked27
  · exact Words.checked28
  · exact Words.checked29
  · exact Words.checked30
  · exact Words.checked31

end Seven.LimbMasks
