module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRankedSpan

@[expose] public section

/-! # Numerical receipts for elementary rows checked on least scalar prefixes -/

namespace Seven.GateSheet.Scalars

open GateBits GateTable

def base (j : Nat) (k : Kind) : Nat :=
  if j=0 then (if k=.run then 7 else 2) else (if k=.run then 49 else 14)

def radices (ks : List Kind) : List Nat :=
  List.ofFn fun j : Fin ks.length => base j.val ks[j.val]

def doubleDigit (k : Kind) (first : Bool) (d : Nat) : Nat :=
  if first && k != .run then d else
  if k=.run then 7*((2*(d/7))%7)+(2*(d%7))%7 else 7*(d/7)+(2*(d%7))%7

def doubleCode (ks : List Kind) (w : Nat) : Nat :=
  let rad := radices ks
  Slice.enc rad (fun j => doubleDigit (ks.getD j .mark) (decide (j=0)) (fetch rad w j))

def orbit (ks : List Kind) (bad : List Nat) : List Nat :=
  bad ++ bad.map (doubleCode ks) ++ bad.map (fun w => doubleCode ks (doubleCode ks w))

def representatives (ks : List Kind) : List Nat :=
  (List.range (Slice.size (radices ks))).filter fun w =>
    decide (w ≤ doubleCode ks w ∧ w ≤ doubleCode ks (doubleCode ks w))

/-- The graph-free mirror uses the original order of the edge list; the
mixed-radix checker groups the unaltered edges before the boundary rules. -/
def agrees (m : PrintModel) (r : ModeRow) : Bool :=
  let l := m.layout r.code
  let s := stencil m r.code
  decide (r.cut ≤ l.cells.length) &&
    (decide (l.cells.map (fun c => mirrorKind c.kind) = s.kinds) &&
     s.rules.all (fun e => decide (e ∈ spanRules l)))

/-- An address is supplied separately for every actual multiplier image.
Words may recur if a fixed orbit has fewer than three elements. -/
def located (src dst : List Nat) (addresses : Array Nat) : Bool :=
  let s := src.toArray
  let d := dst.toArray
  (List.range src.length).all fun i => decide (d[addresses[i]!]? = some s[i]!)

def Receipt (m : PrintModel) (w : Nat) (bad : List Nat) : Prop :=
  ∃ (r : ModeRow) (ids addresses : Array Nat), r.code=w ∧ agrees m r=true ∧
    representatives (((m.layout r.code).cells.take r.cut).map Cell.kind)=ids.toList ∧
    r.Ranked m ids 0 ids.size ∧ located (orbit ((m.layout r.code).cells.map Cell.kind) r.bad) bad addresses=true

/-- Write each long orbit and each inclusion only once in the numerical part
of the certificate. The graph-facing reader uses their consequences uniformly. -/
theorem receipt {m : PrintModel} {r : ModeRow} {bad expanded : List Nat}
    {ids addresses : Array Nat} {pre : List Kind} (geometry : agrees m r=true)
    (index : ((m.layout r.code).cells.take r.cut).map Cell.kind=pre)
    (reps : representatives pre=ids.toList) (complete : r.Ranked m ids 0 ids.size)
    (words : orbit ((m.layout r.code).cells.map Cell.kind) r.bad=expanded)
    (places : located expanded bad addresses=true) : Receipt m r.code bad :=
  ⟨r,ids,addresses,rfl,geometry,by rw [index]; exact reps,complete,by rw [words]; exact places⟩

end Seven.GateSheet.Scalars
