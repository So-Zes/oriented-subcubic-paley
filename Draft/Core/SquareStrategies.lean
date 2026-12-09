module

public import Draft.Core.SquareMasks

@[expose] public section

/-!
# Realizing a strategy at the boundary of a square

A strategy prescribes a pair inequality, directed arc, two disjoint
requests, or an oriented tree attached to the four ports. Its bit mask
covers every boundary colouring that satisfies the prescription.
-/

namespace Seven.SquareMasks

inductive Strategy where
  | full
  | unequal (i j : Fin 4)
  | twoUnequal (i j k l : Fin 4)
  | arc (i j : Fin 4)
  | twoArcs (i j k l : Fin 4)
  | tree (i j k l : Fin 4) (signs : Fin 32)
  deriving DecidableEq

namespace Strategy

def Realizes (b : Labels) : Strategy → Prop
  | .full => True
  | .unequal i j => b i ≠ b j
  | .twoUnequal i j k l => b i ≠ b j ∧ b k ≠ b l
  | .arc i j => incident true (b i) (b j)
  | .twoArcs i j k l => incident true (b i) (b j) ∧ incident true (b k) (b l)
  | .tree i j k l signs => ∃ p q : Fin 7, incident (signs.val.testBit 4) p q ∧
      incident (signs.val.testBit 0) p (b i) ∧ incident (signs.val.testBit 1) p (b j) ∧
      incident (signs.val.testBit 2) q (b k) ∧ incident (signs.val.testBit 3) q (b l)

/-- A mask for a binary relation, supplied as one seven-bit row per label. -/
def pairMask (i j : Fin 4) (row : Fin 7 → ℕ) : ℕ :=
  any7 fun x => col i (2^x.val) &&& col j (row x)

theorem pair_bit {b : Labels} (normal : b 0 = 0) (i j : Fin 4) (row : Fin 7 → ℕ) :
    (pairMask i j row).testBit (index b) = true ↔ (row (b i)).testBit (b j).val = true := by
  simp only [pairMask, any7_bit, Nat.testBit_and, Bool.and_eq_true, col_bit normal,
    Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro ⟨x, eq, bit⟩
    obtain rfl : x = b i := Fin.ext (by omega)
    exact bit
  · exact fun bit => ⟨b i, rfl, bit⟩

def different (x : Fin 7) : ℕ := 127 ^^^ 2^x.val

theorem different_bit : ∀ (x y : Fin 7),
    (different x).testBit y.val = true ↔ x ≠ y := by decide +kernel

def mask : Strategy → ℕ
  | .full => Slice.ones radix
  | .unequal i j => pairMask i j different
  | .twoUnequal i j k l => pairMask i j different &&& pairMask k l different
  | .arc i j => pairMask i j (near true)
  | .twoArcs i j k l => pairMask i j (near true) &&& pairMask k l (near true)
  | .tree i j k l signs => any7 fun p => any7 fun q =>
      guarded (fixed signs.val 4 p q) (col i (near (signs.val.testBit 0) p) &&&
        (col j (near (signs.val.testBit 1) p) &&& (col k (near (signs.val.testBit 2) q) &&&
          col l (near (signs.val.testBit 3) q))))

theorem mask_bit {b : Labels} (normal : b 0 = 0) (r : Strategy) :
    r.mask.testBit (index b) = true ↔ r.Realizes b := by
  cases r with
  | full => simp [mask, Realizes, index, Slice.ones_bit (digit_ok normal)]
  | unequal i j => simp [mask, Realizes, pair_bit normal, different_bit]
  | twoUnequal i j k l =>
    simp only [mask, Realizes, Nat.testBit_and, Bool.and_eq_true, pair_bit normal, different_bit]
  | arc i j => simp only [mask, Realizes, pair_bit normal, near_bit]
  | twoArcs i j k l =>
    simp only [mask, Realizes, Nat.testBit_and, Bool.and_eq_true, pair_bit normal, near_bit]
  | tree i j k l signs =>
    simp only [mask, Realizes, any7_bit, guarded_bit, fixed, near_bit, Nat.testBit_and,
      Bool.and_eq_true, col_bit normal]

theorem realize_translate (r : Strategy) {b : Labels} (good : r.Realizes b) (k : Fin 7) :
    r.Realizes (fun i => b i + k) := by
  cases r with
  | tree i j l m sig =>
    obtain ⟨p,q,mid,a,c,d,e⟩ := good
    exact ⟨p+k,q+k,(incident_translate ..).2 mid,(incident_translate ..).2 a,
      (incident_translate ..).2 c,(incident_translate ..).2 d,(incident_translate ..).2 e⟩
  | full => trivial
  | unequal i j => exact fun eq => good (add_right_cancel eq)
  | twoUnequal i j l m =>
    exact ⟨fun eq => good.1 (add_right_cancel eq),fun eq => good.2 (add_right_cancel eq)⟩
  | arc i j => exact (incident_translate ..).2 good
  | twoArcs i j l m => exact ⟨(incident_translate ..).2 good.1,(incident_translate ..).2 good.2⟩

/-- All labels, including boundary colours whose first entry is nonzero,
extend whenever the kernel checks containment of the two masks. -/
theorem extends_of_check (r : Strategy) {o : ℕ} (check : r.mask &&& squareMask o = r.mask)
    {b : Labels} (good : r.Realizes b) : ∃ a, Fits o a b := by
  let t : Labels := fun i => b i + -(b 0)
  have normal : t 0 = 0 := by simp [t]
  have hit := (r.mask_bit normal).2 (r.realize_translate good (-(b 0)))
  have inc := congrArg (fun m : ℕ => m.testBit (index t)) check
  change (r.mask &&& squareMask o).testBit (index t) = r.mask.testBit (index t) at inc
  rw [Nat.testBit_and, hit, Bool.true_and] at inc
  obtain ⟨a, fit⟩ := square_bit normal inc
  exact ⟨fun i => a i + b 0, by simpa [t,add_assoc] using fit.translate (b 0)⟩

def Legal : Strategy → Prop
  | .full => True
  | .unequal i j | .arc i j => i ≠ j
  | .twoUnequal i j k l | .twoArcs i j k l | .tree i j k l _ => [i,j,k,l].Nodup

instance (r : Strategy) : Decidable r.Legal := by cases r <;> unfold Legal <;> infer_instance

end Strategy
end Seven.SquareMasks
