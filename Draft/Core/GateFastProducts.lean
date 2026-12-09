module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateJointSpacing

@[expose] public section

/-!
# Exterior products for wide and one-column biclique frames

The bit read at `x*n+y` records exactly the two component bits. A
one-column grid can therefore use the first mask directly. When the
second dimension is large, two fixed spacing masks serve every hub
list using those dimensions.
-/

namespace Seven.GateStar.Masks

structure Product (m n : Nat) where
  eval : Nat → Nat → Nat
  bit : ∀ a b {x y : Nat}, x < m → y < n →
    (eval a b).testBit (x*n+y) = (a.testBit x && b.testBit y)

def Product.column (m : Nat) : Product m 1 where
  eval a b := if b.testBit 0 then a else 0
  bit := by
    intro a b x y hx hy
    simpa [Spacing.pair] using Spacing.pair_bit a b hx hy

def Product.cached {m n : Nat} (copies lanes : Nat) (wide : m < n) (hn : 1 < n)
    (copy_eq : copies = Spacing.stripe (n-1) m) (lane_eq : lanes = Spacing.stripe n m) :
    Product m n where
  eval a b := (((a % 2^m) * copies) &&& lanes) * (b % 2^n)
  bit := by
    intro a b x y hx hy
    have nonunit : n ≠ 1 := by omega
    simpa only [Spacing.pair, ite_eq_right nonunit, ite_eq_left wide, Spacing.spaced, copy_eq, lane_eq]
      using Spacing.pair_bit a b hx hy

def Product.rectangle {D : Dimensions} (p : Product D.first D.second) (T : Tables) (w : Nat) : Nat :=
  let hs := Joint.unpack w
  let third := hs.foldr (fun h tail => Nat.lor tail (T.third h)) 0
  if hs.all (fun h => decide (h < 343)) && (third == Joint.mask D.third) then
    p.eval (common T.first (Joint.mask D.first) hs) (common T.second (Joint.mask D.second) hs)
  else 0

theorem Product.rectangle_claim {D : Dimensions} (p : Product D.first D.second) (T : Tables) (w : Nat) :
    Claim D T (p.rectangle T w) := by
  intro x y z hx hy hz hit
  apply Masks.rectangle_claim D T w hx hy hz
  dsimp only [Product.rectangle] at hit
  dsimp only [Masks.rectangle]
  split at hit <;> rename_i condition
  · rw [ite_eq_left condition, Joint.grid_bit _ _ hx hy]
    exact (p.bit _ _ hx hy).symm.trans hit
  · simp at hit

theorem Cover.product {D T area} (p : Product D.first D.second) (words : List Nat)
    (ok : words.foldr (fun w tail => tail ||| p.rectangle T w) 0 = area) : Cover D T area := by
  constructor
  intro x y z hx hy hz hit
  obtain ⟨w, _, present⟩ := (fold_witness words (p.rectangle T) _).1 (ok.symm ▸ hit)
  exact p.rectangle_claim T w hx hy hz present

end Seven.GateStar.Masks
