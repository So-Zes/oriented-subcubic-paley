module

public import Draft.Core.WordMaskData

@[expose] public section

/-!
# The nine front rows with two open arm colours

Rows are indexed by the two choices in `{1,2,4}`. B uses initial ports
zero and c. E uses the shared arm at zero and the auxiliary colour r−δ
of the truncated run. A representative stores nine masks and its two
control bits in one natural number.
-/

namespace Seven.TwoOpen

open CleanWindow OneOpen

abbrev Family := Fin 5
abbrev Pair := Fin 9

def isE (g : Family) : Bool := decide (2 ≤ g.val)
def origin : Family → Colour := ![0,1,0,1,3]
def first (p : Pair) : Slot := ⟨p.val/3,by omega⟩
def second (p : Pair) : Slot := ⟨p.val%3,Nat.mod_lt _ (by decide)⟩
def pair (a b : Slot) : Pair := ⟨3*a.val+b.val,by omega⟩

def side (w : ℕ) := w.testBit 63
def previous (w : ℕ) := w.testBit 64
def rowAt (w : ℕ) (p : Pair) := chunk w p.val

def check (w : ℕ) (t prev : Bool) (U : Pair → Mask) : Bool :=
  (side w == t) && (!(previous w) || prev) && (List.finRange 9).all fun p => AlternatingPath.includes (U p) (rowAt w p)

theorem read {w : ℕ} {t prev : Bool} {U : Pair → Mask} (ok : check w t prev U = true) :
    side w = t ∧ (previous w = true → prev = true) ∧ ∀ p x, bit (rowAt w p) x = true → bit (U p) x = true := by
  obtain ⟨controls,rows⟩ := Bool.and_eq_true_iff.1 ok
  obtain ⟨kind,flag⟩ := Bool.and_eq_true_iff.1 controls
  exact ⟨beq_iff_eq.1 kind,fun h => by simpa only [h,Bool.not_true,Bool.false_or] using flag,
    fun p x hx => AlternatingPath.includes_sound (List.all_eq_true.1 rows p (List.mem_finRange p)) hx⟩

def bStart (c : Colour) (t : Bool) (p : Pair) : Mask :=
  if c = 0 ∧ first p ≠ second p then 0 else
    sweep t (meet (neighbourhood true (arm (first p))) (neighbourhood true (c+arm (second p))))

def allowedPair (g : Family) (p : Pair) : Bool :=
  if g.val=2 then first p != second p else if g.val=3 then (427 : ℕ).testBit p.val else (413 : ℕ).testBit p.val

def eStart (w : ℕ) (g : Family) (p : Pair) : Mask := if allowedPair g p then
  sweep true (meet (OneOpen.rowAt w (first p)) (neighbourhood false (origin g - arm (second p)))) else 0

def stepRows (g : Family) (w : ℕ) (i : Fin 28) (p : Pair) : Mask :=
  let L := if isE g then neighbourhood (side w) ⟨i.val%7,Nat.mod_lt _ (by decide)⟩ else palette (side w) i
  sweep (!(side w)) (meet (rowAt w p) L)

def stepTest (g : Family) (w target : ℕ) (i : Fin 28) : Bool :=
  if isE g then decide (7 ≤ i.val) || check target (!(side w)) false (stepRows g w i)
  else (previous w && pinned i) || check target (!(side w)) (pinned i) (stepRows g w i)

def runEnd (a r : Colour) := sweep false (meet (neighbourhood true a) (neighbourhood false r))

def anyRows {α : Type*} (l : List α) (f : α → Mask) : Mask := l.foldr (fun x acc => join (f x) acc) 0

theorem bit_any {α : Type*} (l : List α) (f : α → Mask) (x : Colour) :
    bit (anyRows l f) x = true ↔ ∃ a ∈ l, bit (f a) x = true := by
  induction l with
  | nil => simp [anyRows,bit]
  | cons a l ih =>
    change bit (join (f a) (anyRows l f)) x = true ↔ _
    simp [bit_join,ih]

def bothEnds (w : ℕ) (c r s : Colour) : Mask := anyRows (List.finRange 9) fun p =>
  meet (rowAt w p) (meet (runEnd (arm (first p)) r) (runEnd (c+arm (second p)) s))

def eEnds (w : ℕ) (r q : Colour) : Mask := anyRows (List.finRange 9) fun p =>
  meet (rowAt w p) (meet (neighbourhood true (arm (first p)))
    (sweep true (meet (neighbourhood true q) (neighbourhood false (r-arm (second p))))))

/-- Translate a label set by −c when the surviving open arm has its
initial port at c. -/
def translated (c : Colour) (m : Mask) : Mask := chunk ((129*m.val) >>> c.val) 0

theorem bit_translated : ∀ (c : Colour) (m : Mask) (x : Colour), bit (translated c m) x = bit m (x+c) := by
  decide +kernel

def oneEnds (w : ℕ) (c : Colour) (fromFirst : Bool) (r : Colour) (j : Slot) : Mask :=
  let U := anyRows (List.finRange 3) fun i => if fromFirst then
    meet (rowAt w (pair i j)) (runEnd (arm i) r) else
    meet (rowAt w (pair j i)) (runEnd (c+arm i) r)
  sweep true (if fromFirst then translated c U else U)

end Seven.TwoOpen
