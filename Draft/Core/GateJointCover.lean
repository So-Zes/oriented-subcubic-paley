module

public import Draft.Core.GateStarPlanes

@[expose] public section

/-!
# A cover on the two first stars of a biclique

An exterior pair numbered `x * n + y` is compatible with a hub triple
when both star projections contain the corresponding bit. For a list of
hub triples, intersect the pair masks and take the union of the third
projections. If that union contains every possible third-star input,
all pairs in the intersection can be used. Tables share these two masks
between all the witness lists of the same frame.
-/

namespace Seven.GateStar.Joint

abbrev Page := List (List (Nat × Nat))

def mask (width : Nat) : Nat := 2^width - 1

/-- The two coordinate bits occupy disjoint blocks of width `n`. -/
def grid (m n a b : Nat) : Nat :=
  Slice.copies n (b % 2^n) a m

theorem grid_bit {m n x y : Nat} (a b : Nat) (hx : x < m) (hy : y < n) :
    (grid m n a b).testBit (x*n+y) = (a.testBit x && b.testBit y) := by
  rw [grid, Slice.copies_bit a (Nat.mod_lt _ (Nat.two_pow_pos n)) hy hx]
  simp [Nat.testBit_mod_two_pow, hy]

def pages (f : Nat → Nat × Nat) : Page :=
  (List.range 7).map fun p => (List.range 49).map fun q => f (49*p+q)

def entry (T : Page) (h : Nat) : Nat × Nat :=
  (T.getD (h/49) []).getD (h%49) (0,0)

private theorem range_at {α : Type} (f : Nat → α) (fallback : α) {i n : Nat} (hi : i < n) :
    ((List.range n).map f).getD i fallback = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem entry_pages (f : Nat → Nat × Nat) {h : Nat} (hh : h < 343) :
    entry (pages f) h = f h := by
  unfold entry pages
  rw [range_at _ _ (by omega : h/49 < 7), range_at _ _ (Nat.mod_lt h (by decide))]
  rw [Nat.div_add_mod]

def chart (m n : Nat) (a b c : Projection) : Page :=
  pages fun h => (grid m n (a.view h) (b.view h), c.view h)

def collect (T : Page) (top : Nat) : List Nat → Nat × Nat
  | [] => (top, 0)
  | h :: hs =>
    let tail := collect T top hs
    let cell := entry T h
    (cell.1 &&& tail.1, cell.2 ||| tail.2)

def region (T : Page) (top last : Nat) (hs : List Nat) : Nat :=
  let r := collect T top hs
  if hs.all (fun h => decide (h < 343)) && (r.2 == last) then r.1 else 0

def cover (T : Page) (top last : Nat) : List (List Nat) → Nat
  | [] => 0
  | hs :: rest => region T top last hs ||| cover T top last rest

/-- A block of witness lists can be certified independently. -/
theorem cover_append (T : Page) (top last : Nat) (rs ss : List (List Nat)) :
    cover T top last (rs ++ ss) = cover T top last rs ||| cover T top last ss := by
  induction rs with
  | nil => simp [cover]
  | cons r rs ih => simp only [List.cons_append, cover, ih, Nat.or_assoc]

/-- A leading marker fixes the number of nine-bit hub indices, including any final zeroes. -/
def unpackAux (w : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => (w &&& 511) :: unpackAux (w >>> 9) k

def unpack (w : Nat) : List Nat := unpackAux w (w.log2 / 9)

def Claim (T : Page) (top last area : Nat) : Prop :=
  ∃ rs, cover T top last rs = area

theorem packed {T : Page} {top last area : Nat} (words : List Nat)
    (checked : cover T top last (words.map unpack) = area) : Claim T top last area :=
  ⟨_, checked⟩

theorem Claim.join {T : Page} {top last x y : Nat} (l : Claim T top last x) (r : Claim T top last y) :
    Claim T top last (x ||| y) := by
  obtain ⟨a, ha⟩ := l
  obtain ⟨b, hb⟩ := r
  exact ⟨a ++ b, by rw [cover_append, ha, hb]⟩

private theorem cover_mem {T : Page} {top last j : Nat} {rows : List (List Nat)}
    (covered : (cover T top last rows).testBit j = true) :
    ∃ hs ∈ rows, (region T top last hs).testBit j = true := by
  induction rows with
  | nil => simp [cover] at covered
  | cons hs rows ih =>
    rcases Bool.or_eq_true_iff.1 ((Nat.testBit_or ..) ▸ covered) with here | tail
    · exact ⟨hs, List.mem_cons_self, here⟩
    · obtain ⟨k, hk, bit⟩ := ih tail
      exact ⟨k, List.mem_cons_of_mem _ hk, bit⟩

private theorem first_mem {T : Page} {top j h : Nat} {hs : List Nat}
    (first : (collect T top hs).1.testBit j = true) (member : h ∈ hs) :
    (entry T h).1.testBit j = true := by
  induction hs with
  | nil => cases member
  | cons k ks ih =>
    have bits := Bool.and_eq_true_iff.1 ((Nat.testBit_and ..) ▸ first)
    rcases List.mem_cons.1 member with rfl | tail
    · exact bits.1
    · exact ih bits.2 tail

private theorem third_mem {T : Page} {top z : Nat} {hs : List Nat}
    (third : (collect T top hs).2.testBit z = true) :
    ∃ h ∈ hs, (entry T h).2.testBit z = true := by
  induction hs with
  | nil => simp [collect] at third
  | cons h hs ih =>
    rcases Bool.or_eq_true_iff.1 ((Nat.testBit_or ..) ▸ third) with here | tail
    · exact ⟨h, List.mem_cons_self, here⟩
    · obtain ⟨k, hk, bit⟩ := ih tail
      exact ⟨k, List.mem_cons_of_mem _ hk, bit⟩

theorem witness {a b c : Projection} {m n q : Nat} {rs : List (List Nat)}
    (checked : cover (chart m n a b c) (mask (m*n)) (mask q) rs = mask (m*n))
    {x y z : Nat} (hx : x < m) (hy : y < n) (hz : z < q) :
    ∃ h < 343, (a.view h).testBit x = true ∧ (b.view h).testBit y = true ∧ (c.view h).testBit z = true := by
  have bound := Nat.mul_le_mul_right n hx
  rw [Nat.succ_mul] at bound
  have first : (mask (m*n)).testBit (x*n+y) = true := by
    rw [mask, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  obtain ⟨hs, _, good⟩ := cover_mem (checked.symm ▸ first)
  dsimp only [region] at good
  split at good
  next ok =>
    obtain ⟨valid, covers⟩ := Bool.and_eq_true_iff.1 ok
    have last : (mask q).testBit z = true := by
      rw [mask, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hz
    obtain ⟨h, inside, hit⟩ := third_mem ((beq_iff_eq.1 covers).symm ▸ last)
    have hh := of_decide_eq_true (List.all_eq_true.1 valid h inside)
    have bits := first_mem good inside
    rw [chart, entry_pages _ hh] at bits hit
    change (grid m n (a.view h) (b.view h)).testBit (x*n+y) = true at bits
    rw [grid_bit _ _ hx hy] at bits
    exact ⟨h, hh, (Bool.and_eq_true_iff.1 bits).1, (Bool.and_eq_true_iff.1 bits).2, hit⟩
  next => simp at good

end Seven.GateStar.Joint
