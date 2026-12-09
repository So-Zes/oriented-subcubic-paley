module

public import Draft.Core.GateReading

@[expose] public section

/-!
# Gate rows as products of local lists

Each central colouring supplies one list of possible values for each
boundary digit. Repeating the suffix block only in the positions of the
current list forms the mixed-radix rectangle in a single pass.
-/

namespace Seven.GateTable

/-- Semantic coverage, independent of how its mixed-radix check is split. -/
def Covers (ks : List Kind) (rs : List Rule) (bad : List ℕ) : Prop :=
  ∀ O : Outside, O.first 0=0 → Slice.enc (radices ks) (digits ks O) ∉ bad →
    ∃ c : ℕ → Fin 7, ∀ r ∈ rs, r.Fits c O

theorem cover_of_table {ks : List Kind} {rs : List Rule} {ws bad : List ℕ} (tags : rs.all (Rule.tagged ks)=true)
    (table : coverage (radices ks) rs ws ||| exceptions bad=Slice.ones (radices ks)) : Covers ks rs bad := by
  intro O zero clear
  exact covered table (digits ks O) O zero (digits_ok ks O)
    (fun r hr => r.reads_of_tagged (List.all_eq_true.1 tags r hr) O) clear

theorem Covers.physical {ks : List Kind} {rs : List Rule} {bad : List ℕ} {T : GateShape}
    {D R : ArcPin.ArcSet} (cover : Covers ks rs bad) (N : Names)
    (listing : ∀ p ∈ T.pieces, ∃ r ∈ rs, Matches T.core N p r)
    (clear : ∀ f : ℕ → Fin 7, QMap D f → (∀ e ∈ R, f e.1≠f e.2) →
      Slice.enc (radices ks) (digits ks (N.normal f)) ∉ bad) : T.Certificate D R := by
  intro f directed unequal
  obtain ⟨c,fit⟩ := cover (N.normal f) (N.normal_zero f) (clear f directed unequal)
  exact ⟨_,fun p hp => by obtain ⟨r,hr,h⟩ := listing p hp; exact h.fits f c (fit r hr)⟩

def box (mask : ℕ → ℕ → ℕ) (base : ℕ) : List ℕ → ℕ
  | [] => 1
  | b :: bs => Slice.copies (Slice.size bs) (box mask (base+1) bs) (mask base b) b

theorem box_lt (mask : ℕ → ℕ → ℕ) (base : ℕ) (rad : List ℕ) : box mask base rad < 2^Slice.size rad := by
  induction rad generalizing base with
  | nil => exact (by decide +kernel : 1 < 2^1)
  | cons b bs ih => exact Slice.copies_lt _ (ih (base+1)) b

theorem box_live {mask : ℕ → ℕ → ℕ} {base : ℕ} {rad : List ℕ} {d : ℕ → ℕ} (ok : Slice.Ok rad d)
    (live : (box mask base rad).testBit (Slice.enc rad d)=true) {j : ℕ} (hj : j < rad.length) :
    (mask (base+j) rad[j]).testBit (d j)=true := by
  induction rad generalizing base d j with
  | nil => simp at hj
  | cons b bs ih =>
    change (Slice.copies _ _ _ _).testBit (d 0 * Slice.size bs + Slice.enc bs (fun i => d (i+1)))=true at live
    rw [Slice.copies_bit _ (box_lt _ _ _) (Slice.enc_lt ok.tail) ok.head,Bool.and_eq_true] at live
    cases j with
    | zero => simpa using live.1
    | succ j =>
      have kept := ih ok.tail live.2 (j:=j) (by simpa using hj)
      simpa only [show base+1+j=base+(j+1) by omega,List.getElem_cons_succ] using kept

/-- All rules using this column, intersected before the large block is tiled. -/
def localMask (c : ℕ → Fin 7) (j b : ℕ) : List Rule → ℕ
  | [] => 2^b-1
  | .direct _ _ :: rs => localMask c j b rs
  | .port k x y i :: rs => if i=j then k.atPort j (c x) (c y) &&& localMask c j b rs else localMask c j b rs

private theorem local_rule {c : ℕ → Fin 7} {j b t : ℕ} {k : Kind} {x y : ℕ} {rs : List Rule}
    (member : .port k x y j ∈ rs) (live : (localMask c j b rs).testBit t=true) :
    (k.atPort j (c x) (c y)).testBit t=true := by
  induction rs with
  | nil => simp at member
  | cons r rs ih =>
    rcases List.mem_cons.1 member with eq | rest
    · subst r
      simp only [localMask,ite_true,Nat.testBit_and,Bool.and_eq_true] at live
      exact live.1
    · apply ih rest
      cases r with
      | direct => exact live
      | port k' x' y' i =>
        by_cases equal : i=j
        · simp only [localMask,ite_eq_left equal,Nat.testBit_and,Bool.and_eq_true] at live
          exact live.2
        · simpa only [localMask,ite_eq_right equal] using live

def oldArcs (c : ℕ → Fin 7) (rs : List Rule) : Bool :=
  rs.all fun r => match r with
    | .direct x y => Slice.arcT.testBit (7*(c x).val+(c y).val)
    | .port .. => true

def rectangle (rad : List ℕ) (rs : List Rule) (w : ℕ) : ℕ :=
  let c := colour w
  if oldArcs c rs then box (fun j b => localMask c j b rs) 0 rad else 0

private theorem rectangle_sound {ks : List Kind} {rs : List Rule} (tags : rs.all (Rule.tagged ks)=true)
    (O : Outside) (zero : O.first 0=0) {w : ℕ}
    (live : (rectangle (radices ks) rs w).testBit (Slice.enc (radices ks) (digits ks O))=true) :
    ∀ r ∈ rs, r.Fits (colour w) O := by
  have checked : oldArcs (colour w) rs=true := by
    by_contra h
    simp [rectangle,h] at live
  rw [rectangle,ite_eq_left checked] at live
  intro r hr
  cases r with
  | direct x y => exact (palette_arc_iff _ _).1 (List.all_eq_true.1 checked _ hr)
  | port k x y i =>
    have read := Rule.reads_of_tagged (List.all_eq_true.1 tags _ hr) O
    obtain ⟨idx,digit⟩ := read
    have mask := box_live (digits_ok ks O) live idx
    simp only [Nat.zero_add] at mask
    have hit := local_rule hr mask
    exact (k.port_bit O i zero _ _).1 (digit ▸ hit)

def rectangles (rad : List ℕ) (rs : List Rule) : List ℕ → ℕ
  | [] => 0
  | w :: ws => rectangle rad rs w ||| rectangles rad rs ws

theorem box_cover {ks : List Kind} {rs : List Rule} {ws bad : List ℕ} (tags : rs.all (Rule.tagged ks)=true)
    (table : rectangles (radices ks) rs ws ||| exceptions bad=Slice.ones (radices ks)) : Covers ks rs bad := by
  intro O zero clear
  let d := digits ks O
  let rad := radices ks
  have ok := digits_ok ks O
  have all := congrArg (fun w : ℕ => w.testBit (Slice.enc rad d)) table
  rw [Nat.testBit_or,Slice.ones_bit ok,Bool.or_eq_true] at all
  have existsBit := all.resolve_right (fun h => clear ((exception_bit ..).1 h))
  clear table all
  induction ws with
  | nil => simp [rectangles] at existsBit
  | cons w ws ih =>
    rw [rectangles,Nat.testBit_or,Bool.or_eq_true] at existsBit
    exact existsBit.elim (fun here => ⟨_,rectangle_sound tags O zero here⟩) ih

end Seven.GateTable
