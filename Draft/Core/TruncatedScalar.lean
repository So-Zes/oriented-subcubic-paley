module

public import Draft.Core.TruncatedOpenData

@[expose] public section

/-!
# An open run along the fixed-letter segment of a truncation

The starting site has a front missing at most one colour. A fixed label
at the next site starts the F family. Every further site on the segment
has a fixed label, and the far end must meet its remaining exterior arc.
-/

namespace Seven.OneOpen.Truncated

open CleanWindow

abbrev Index := Fin 324

def record (i : Index) := (profiles[i.val/32]! >>> (23*(i.val%32))) % (2^23)
def lookup (w n : ℕ) : Index := ⟨((w >>> (9*n)) % 512) % 324,Nat.mod_lt _ (by decide)⟩

def omitted (z : Colour) : Mask := ⟨127 ^^^ (2^z.val),Nat.xor_lt_two_pow (n := 7) (by decide) (single z).isLt⟩

def startRows (z x : Colour) (j : Slot) : Mask := sweep true (meet
  (sweep false (meet (neighbourhood true (arm j)) (omitted z))) (neighbourhood false x))

def fixedRows (w : ℕ) (x : Colour) (j : Slot) : Mask :=
  sweep (!(side w)) (meet (rowAt w j) (neighbourhood (side w) x))

def seed (z x : Colour) := lookup startTable (7*z.val+x.val)
def next (i : Index) (x : Colour) := lookup stepRows[i.val/32]! (7*(i.val%32)+x.val)

/-- All seven in-neighbourhoods meet exactly the masks selected by this bit table. -/
def meets_every (m : Mask) : Bool := (340256401073810070875794529045612371968 : ℕ).testBit m.val

theorem meets_every_sound : ∀ m : Mask, meets_every m = true → ∀ x : Colour,
    (meet m (neighbourhood false x)).val ≠ 0 := by decide +kernel

def checkedStep (i : Index) (x : Colour) : Bool :=
  let w := record i
  check (record (next i x)) (!(side w)) true (fixedRows w x)

def checkedEnd (i : Index) : Bool :=
  let w := record i
  meets_every (collected w (closing 3)) &&
    meets_every (collected w (closing 5)) && meets_every (collected w (closing 6))

def colourAt (n : ℕ) : Colour := ⟨n%7,Nat.mod_lt _ (by decide)⟩
def stateAt (n : ℕ) : Index := ⟨n%324,Nat.mod_lt _ (by decide)⟩

def rowValid (i : Index) : Bool :=
  checkedEnd i && (List.range 7).all fun j => checkedStep i (colourAt j)

def blockValid (block : Fin 11) : Bool :=
  (List.range 32).all fun j => rowValid (stateAt (32*block.val+j))

theorem block_read (all : ∀ i, blockValid i = true) (i : Index) : rowValid i = true := by
  let b : Fin 11 := ⟨i.val/32,by omega⟩
  have seen := List.all_eq_true.1 (all b) (i.val%32) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
  have eq : stateAt (32*b.val+i.val%32)=i := by
    apply Fin.ext
    change (32*(i.val/32)+i.val%32)%324 = i.val
    omega
  simpa only [eq] using seen

end Seven.OneOpen.Truncated
