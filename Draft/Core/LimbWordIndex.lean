module

public import Draft.Core.LimbWordRows0
public import Draft.Core.LimbWordRows1
public import Draft.Core.LimbWordRows2
public import Draft.Core.LimbWordRows3
public import Draft.Core.LimbWordRows4
public import Draft.Core.LimbWordRows5
public import Draft.Core.LimbWordRows6
public import Draft.Core.LimbWordRows7
public import Draft.Core.LimbWordRows8
public import Draft.Core.LimbWordRows9
public import Draft.Core.LimbWordRows10
public import Draft.Core.LimbWordRows11
public import Draft.Core.LimbWordRows12
public import Draft.Core.LimbWordRows13
public import Draft.Core.LimbWordRows14
public import Draft.Core.LimbWordRows15

@[expose] public section

/-! The two indexed arrays for all signs of a two-site limb. -/

namespace Seven.LimbMasks

def denseTable (s : Fin 32) : Array Nat := #[
    Words.dense0, Words.dense1, Words.dense2, Words.dense3,
    Words.dense4, Words.dense5, Words.dense6, Words.dense7,
    Words.dense8, Words.dense9, Words.dense10, Words.dense11,
    Words.dense12, Words.dense13, Words.dense14, Words.dense15,
    Words.dense16, Words.dense17, Words.dense18, Words.dense19,
    Words.dense20, Words.dense21, Words.dense22, Words.dense23,
    Words.dense24, Words.dense25, Words.dense26, Words.dense27,
    Words.dense28, Words.dense29, Words.dense30, Words.dense31][s.val]?.getD #[]

def scatteredTable (s : Fin 32) : Array Nat := #[
    Words.scattered0, Words.scattered1, Words.scattered2, Words.scattered3,
    Words.scattered4, Words.scattered5, Words.scattered6, Words.scattered7,
    Words.scattered8, Words.scattered9, Words.scattered10, Words.scattered11,
    Words.scattered12, Words.scattered13, Words.scattered14, Words.scattered15,
    Words.scattered16, Words.scattered17, Words.scattered18, Words.scattered19,
    Words.scattered20, Words.scattered21, Words.scattered22, Words.scattered23,
    Words.scattered24, Words.scattered25, Words.scattered26, Words.scattered27,
    Words.scattered28, Words.scattered29, Words.scattered30, Words.scattered31][s.val]?.getD #[]

end Seven.LimbMasks
