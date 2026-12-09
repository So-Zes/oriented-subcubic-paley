module

public import Draft.Core.GateMaskRectangles

@[expose] public section

/-!
# Combining independent blocks of a biclique certificate

The area is the set of pairs of inputs covered by a block. Retaining it
as an index makes the union of two blocks explicit in its type. Individual
files can therefore check their own hub lists and contribute a single
certificate to the full rectangle.
-/

namespace Seven.GateStar.Masks

structure Cover (D : Dimensions) (T : Tables) (area : Nat) : Prop where
  read : Claim D T area

theorem Cover.packed {D T area} (words : List Nat)
    (ok : words.foldr (fun w tail => tail ||| rectangle D T w) 0 = area) :
    Cover D T area := by
  constructor
  intro x y z hx hy hz hit
  exact Masks.packed words ok hx hy hz hit

theorem Cover.join {D T a b} (left : Cover D T a) (right : Cover D T b) :
    Cover D T (a ||| b) := by
  constructor
  intro x y z hx hy hz hit
  exact Claim.join (D := D) (T := T) (a := a) (b := b) left.read right.read hx hy hz hit

end Seven.GateStar.Masks
