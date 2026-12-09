module

public import Draft.Core.GatePunctureData
public import Draft.Core.GatePackedModel

@[expose] public section

/-! # Finite counts of paired and effectively punctured arcs in the printed stencil -/

namespace Seven.GateCore

open GateTable PairTable

def punctureWord (j : Tag) (paired : Bool) (e : Edge) : ℕ :=
  (punctures[2*j.val+paired.toNat]! >>> (24*(arcs j).idxOf e)) &&& 16777215

def useful (j : Tag) (paired : Bool) (e : Edge) : Bool := punctureWord j paired e != 0

def goodFlag (j : Tag) (state : Edge → Mode) (e : Edge) : Bool := match state e with
  | .direct => false
  | .mark => useful j false e
  | .run => useful j true e

def goodKeys (j : Tag) (state : Edge → Mode) := (arcs j).toFinset.filter fun e => goodFlag j state e=true

def runKeys (j : Tag) (state : Edge → Mode) := (arcs j).toFinset.filter fun e => state e=.run

def RowBudget (j : Tag) (state : Edge → Mode) : Prop :=
  let r := (runKeys j state).card
  let g := (goodKeys j state).card
  (r≤1 ∧ g≤4) ∨ (2 ≤ r ∧ g≤3) ∨ (r=0 ∧ g=5) ∨ (r=0 ∧ g=6) ∨ (r=1 ∧ g=5) ∨ (r=2 ∧ g=4)

end Seven.GateCore
