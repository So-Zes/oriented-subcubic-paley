module

public import Draft.Core.GateBits

@[expose] public section

/-!
# Enumerating the names admitted by an exceptional colour tuple

The representative of a slot is either the slot itself or an earlier
representative with the same colour. The prohibited equalities are pairs
whose two inner neighbours lie at distance at most two.
-/

namespace Seven.GateBits

abbrev Pair := Nat × Nat

def accepted (value : Nat → Nat) (bans : List Pair) (j k : Nat) (prior : List Nat) : Bool :=
  (k==j || prior[k]?==some k) && (value k==value j) &&
    bans.all fun e => e.2!=j || prior[e.1]?!=some k

def partitions (value : Nat → Nat) (bans : List Pair) : Nat → List (List Nat)
  | 0 => [[]]
  | j+1 => (partitions value bans j).flatMap fun prev =>
      ((List.range (j+1)).filter fun k => accepted value bans j k prev).map fun k => prev++[k]

def number (bits : Nat) : List Nat → Nat
  | [] => 0
  | k::rest => k+(number bits rest <<< bits)

def compatible (id : List Nat) (value : Nat → Nat) : Bool :=
  (List.range id.length).all fun j => value j==value (id.getD j 0)

def cleanPairs (n : Nat) (id : List Nat) (pairs : List Pair) : Bool :=
  let endpoints := pairs.flatMap fun e => [e.1,e.2]
  decide (pairs.length<n ∧ endpoints.Nodup) &&
    pairs.all fun e => id[e.1]?==some e.1 && id[e.2]?==some e.2

def denied (pairs : List Pair) (value : Nat → Nat) : Bool := pairs.any fun e => value e.1==value e.2

/-- Every class vector has a legal matching. Its inequalities exclude all
exceptional tuples respecting this same class vector. -/
def matchingTable (n bits bound : Nat) (value : Nat → Nat → Nat) (bad : List Nat)
    (bans : List Pair) (rows : List (Nat × List Pair)) : Bool :=
  bad.all fun w => (partitions (value w) bans n).all fun ids =>
    match rows.lookup (number bits ids) with
    | none => false
    | some pairs => cleanPairs bound ids pairs &&
        bad.all fun t => !compatible ids (value t) || denied pairs (value t)

end Seven.GateBits
