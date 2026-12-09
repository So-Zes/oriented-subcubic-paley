module

public import Draft.Core.GateReading

@[expose] public section

/-!
# Reading physical colours from the exceptional indices of a gate

The bounds in a mixed-radix encoding make each digit uniquely recoverable.
An exceptional tuple can therefore be excluded by the signed port pattern,
or by a directed request on the two exposed colours of its listed slots.
-/

namespace Seven.GateTable

theorem fetch_enc {rad : List ℕ} {d : ℕ → ℕ} (ok : Slice.Ok rad d) {j : ℕ} (h : j < rad.length) :
    fetch rad (Slice.enc rad d) j = d j := by
  induction rad generalizing d j with
  | nil => simp at h
  | cons b bs ih =>
    have tail := Slice.enc_lt ok.tail
    cases j with
    | zero =>
      change (d 0 * Slice.size bs + _) / Slice.size bs = d 0
      rw [Nat.mul_comm (d 0),Nat.mul_add_div (by omega),Nat.div_eq_of_lt tail,Nat.add_zero]
    | succ j =>
      change fetch bs ((d 0 * Slice.size bs + _) % Slice.size bs) j = _
      rw [Nat.mul_add_mod_of_lt tail]
      exact ih ok.tail (by simpa using h)

def readSign (j digit : ℕ) : Bool := if j=0 then digit==1 else decide (7≤digit)

theorem Kind.read_sign {k : Kind} (single : k≠.run) (O : Outside) (j : ℕ) :
    readSign j (k.digit O j) = O.toward j := by
  have small := (O.first j).isLt
  cases k <;> cases s : O.toward j <;> by_cases first : j=0 <;>
    simp [readSign,digit,single,first,s,signed] at * <;> omega

inductive Port where
  | first (j : ℕ)
  | last (j : ℕ)
deriving DecidableEq

def Port.slot : Port → ℕ
  | .first j | .last j => j

def Port.Proper (ks : List Kind) : Port → Prop
  | .first j => j < ks.length
  | .last j => ks[j]? = some .run

def Port.value (O : Outside) : Port → Fin 7
  | .first j => O.first j
  | .last j => O.last j

def Port.name (N : Names) : Port → ℕ
  | .first j => N.first j
  | .last j => N.last j

def Port.read (ks : List Kind) (i : ℕ) : Port → ℕ
  | .first j => if j=0 then 0 else
      let d := fetch (radices ks) i j
      if ks[j]? = some .run then d/7 else d%7
  | .last j => fetch (radices ks) i j % 7

theorem Port.read_enc (p : Port) {ks : List Kind} (h : p.Proper ks) (O : Outside) (zero : O.first 0=0) :
    p.read ks (Slice.enc (radices ks) (digits ks O)) = (p.value O).val := by
  have small (j : ℕ) := (O.first j).isLt
  have small' (j : ℕ) := (O.last j).isLt
  cases p with
  | first j =>
    have idx : j < ks.length := h
    have extract := fetch_enc (digits_ok ks O) (j := j) (by simpa [radices] using idx)
    by_cases j0 : j=0
    · subst j
      simp [read,value,zero]
    · have atJ := List.getElem?_eq_getElem idx
      rw [read,ite_eq_right j0,extract]
      simp only [digits,List.getD_eq_getElem?_getD,atJ,Option.getD_some]
      cases ks[j] <;> cases s : O.toward j <;>
        simp [Kind.digit,paired,signed,value,j0,s] <;> omega
  | last j =>
    have tag : ks[j]? = some .run := h
    obtain ⟨idx,_⟩ := List.getElem?_eq_some_iff.1 tag
    rw [read,fetch_enc (digits_ok ks O) (by simpa [radices] using idx)]
    have lastDigit : digits ks O j = Kind.run.digit O j := by
      simp only [digits,List.getD_eq_getElem?_getD,tag,Option.getD_some]
    rw [lastDigit]
    by_cases j0 : j=0 <;> simp [Kind.digit,j0,paired,value]

def signatureFits (ks : List Kind) (signs i : ℕ) : Bool :=
  (List.range ks.length).all fun j => ks[j]? == some .run ||
    (readSign j (fetch (radices ks) i j) == signs.testBit j)

theorem fits_signature {ks : List Kind} {signs : ℕ} (O : Outside)
    (known : ∀ j < ks.length, ks[j]? ≠ some .run → signs.testBit j = O.toward j) :
    signatureFits ks signs (Slice.enc (radices ks) (digits ks O)) = true := by
  apply List.all_eq_true.2
  intro j hj
  have idx := List.mem_range.1 hj
  by_cases pair : ks[j]? = some .run
  · simp [pair]
  · have tag := List.getElem?_eq_getElem idx
    have reg : ks[j]≠.run := fun e => pair (by simp [tag,e])
    simp only [Bool.or_eq_true,beq_iff_eq]
    right
    rw [fetch_enc (digits_ok ks O) (by simpa [radices] using idx)]
    simpa only [digits,List.getD_eq_getElem?_getD,tag,Option.getD_some] using
      (Kind.read_sign reg O j).trans (known j idx pair).symm

/-- Each exceptional index either has a different boundary direction, or
violates the specific directed request chosen for this direction. -/
def shortCheck (ks : List Kind) (bad : List ℕ) (signs : ℕ) (a b : Port) : Bool :=
  bad.all fun i => !signatureFits ks signs i ||
    !Slice.arcT.testBit (7 * a.read ks i + b.read ks i)

theorem short_clear {ks : List Kind} {bad : List ℕ} {signs : ℕ} {a b : Port}
    (pa : a.Proper ks) (pb : b.Proper ks) (checked : shortCheck ks bad signs a b = true)
    (N : Names) (known : ∀ j < ks.length, ks[j]? ≠ some .run → signs.testBit j = N.toward j)
    (f : ℕ → Fin 7) (asked : paley (f (a.name N)) (f (b.name N))) :
    Slice.enc (radices ks) (digits ks (N.normal f)) ∉ bad := by
  let O := N.normal f
  let z := f (N.first 0)
  have shift : Aut (fun x => x-z) := by simpa [sub_eq_add_neg] using (aut_affine 1 (Or.inl rfl) (-z))
  have labels (p : Port) : p.value O = f (p.name N)-z := by cases p <;> rfl
  have hit : Slice.Arc (a.value O).val (b.value O).val :=
    (palette_arc_iff ..).2 (by rw [labels,labels]; exact shift.paley asked)
  intro member
  have test := List.all_eq_true.1 checked _ member
  rw [fits_signature O known,Bool.not_true,Bool.false_or,Bool.not_eq_true'] at test
  have good := a.read_enc pa O (N.normal_zero f)
  have also := b.read_enc pb O (N.normal_zero f)
  change Slice.arcT.testBit (7 * (a.value O).val + (b.value O).val) = true at hit
  rw [←good,←also] at hit
  exact Bool.false_ne_true (test.symm.trans hit)

end Seven.GateTable
