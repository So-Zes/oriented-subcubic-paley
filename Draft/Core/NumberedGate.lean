module

public import Draft.Core.GateMaskColumns

@[expose] public section

/-!
# A checked row for a numbered cluster gate

A row lists some assignments of central labels. Its disjunction covers every
mixed-radix boundary assignment except an explicit list of indices. The
result supplies colours and all physical arm relations simultaneously.
-/

namespace Seven.GateTable

structure Outside where
  toward : ℕ → Bool
  first : ℕ → Fin 7
  last : ℕ → Fin 7

def Kind.mask : Kind → Fin 7 → Fin 7 → ℕ
  | .tip, x, _ => tips[x.val]!
  | .mark, x, y => marks[paired x y]!
  | .run, x, y => runs[paired x y]!

def Kind.Fits (O : Outside) (j : ℕ) : Kind → Fin 7 → Fin 7 → Prop
  | .tip, x, _ => incident (O.toward j) x (O.first j)
  | .mark, x, y => ∃ a, paley y a ∧ paley a x ∧ incident (O.toward j) a (O.first j)
  | .run, x, y => ∃ a b, paley y a ∧ paley a b ∧ paley b x ∧ paley a (O.first j) ∧ paley (O.last j) b

def Kind.digit (O : Outside) (j : ℕ) (k : Kind) : ℕ :=
  if j=0 then (if k=.run then (O.last j).val else (O.toward j).toNat)
  else if k=.run then paired (O.first j) (O.last j) else signed (O.toward j) (O.first j)

def Kind.atPort (j : ℕ) (k : Kind) (x y : Fin 7) : ℕ :=
  if j=0 then atZero (decide (k=.run)) (k.mask x y) else k.mask x y

theorem Kind.port_bit (k : Kind) (O : Outside) (j : ℕ) (zero : O.first 0=0) (x y : Fin 7) :
    (k.atPort j x y).testBit (k.digit O j) = true ↔ k.Fits O j x y := by
  by_cases first : j=0
  · subst j
    cases k with
    | tip =>
      simpa only [atPort,digit,ite_true,reduceCtorEq,decide_false,ite_false,mask,Fits,zero,signed_zero]
        using tip_bit x (0 : Fin 7) (O.toward 0)
    | mark =>
      simpa only [atPort,digit,ite_true,reduceCtorEq,decide_false,ite_false,mask,Fits,zero,signed_zero]
        using mark_bit x y (0 : Fin 7) (O.toward 0)
    | run =>
      simpa only [atPort,digit,ite_true,decide_true,mask,Fits,zero,paired_zero] using
        run_bit x y (0 : Fin 7) (O.last 0)
  · cases k with
    | tip => simpa [atPort,digit,first,mask,Fits] using tip_bit x (O.first j) (O.toward j)
    | mark => simpa [atPort,digit,first,mask,Fits] using mark_bit x y (O.first j) (O.toward j)
    | run => simpa [atPort,digit,first,mask,Fits] using run_bit x y (O.first j) (O.last j)

inductive Rule where
  | direct (x y : ℕ)
  | port (kind : Kind) (x y j : ℕ)
deriving DecidableEq

def Rule.Fits (c : ℕ → Fin 7) (O : Outside) : Rule → Prop
  | .direct x y => paley (c x) (c y)
  | .port k x y j => k.Fits O j (c x) (c y)

def Rule.Reads (rad : List ℕ) (d : ℕ → ℕ) (O : Outside) : Rule → Prop
  | .direct .. => True
  | .port k _ _ j => j < rad.length ∧ d j = k.digit O j

def Rule.column (rad : List ℕ) (c : ℕ → Fin 7) : Rule → ℕ
  | .direct x y => if Slice.arcN (c x).val (c y).val = 0 then 0 else Slice.ones rad
  | .port k x y j => Slice.dig rad j (k.atPort j (c x) (c y))

theorem Rule.column_bit (r : Rule) (c : ℕ → Fin 7) (O : Outside) (d : ℕ → ℕ) (rad : List ℕ)
    (ok : Slice.Ok rad d) (reads : r.Reads rad d O) (zero : O.first 0=0) :
    (r.column rad c).testBit (Slice.enc rad d) = true ↔ r.Fits c O := by
  cases r with
  | direct x y =>
    have equiv := (Slice.arcN_ne_zero (a := (c x).val) (b := (c y).val)).trans (palette_arc_iff ..)
    by_cases absent : Slice.arcN (c x).val (c y).val = 0
    · simp [column,Fits,absent,← equiv]
    · simp [column,Fits,absent,Slice.ones_bit ok,equiv.1 absent]
  | port k x y j =>
    change (Slice.dig rad j _).testBit _ = true ↔ _
    rw [Slice.dig_bit _ ok reads.1,reads.2]
    exact k.port_bit O j zero _ _

def colour (word v : ℕ) : Fin 7 := Fin.ofNat 7 ((word >>> (3*v)) &&& 7)

def row (rad : List ℕ) (word : ℕ) : List Rule → ℕ
  | [] => Slice.ones rad
  | e :: es => e.column rad (colour word) &&& row rad word es

theorem row_bit {rad : List ℕ} {d : ℕ → ℕ} {O : Outside} (zero : O.first 0=0)
    (ok : Slice.Ok rad d) (word : ℕ) (rs : List Rule) (reads : ∀ r ∈ rs, r.Reads rad d O) :
    (row rad word rs).testBit (Slice.enc rad d) = true ↔ ∀ r ∈ rs, r.Fits (colour word) O := by
  induction rs with
  | nil => simp [row,Slice.ones_bit ok]
  | cons r rs ih =>
    simp only [row,Nat.testBit_and,Bool.and_eq_true,List.forall_mem_cons]
    rw [r.column_bit _ O _ rad ok (reads _ (by simp)) zero,ih (fun e he => reads e (by simp [he]))]

def coverage (rad : List ℕ) (rs : List Rule) : List ℕ → ℕ
  | [] => 0
  | w :: ws => row rad w rs ||| coverage rad rs ws

def exceptions : List ℕ → ℕ
  | [] => 0
  | i :: rest => 2^i ||| exceptions rest

theorem exception_bit (bad : List ℕ) (i : ℕ) : (exceptions bad).testBit i = true ↔ i ∈ bad := by
  induction bad with
  | nil => simp [exceptions]
  | cons j js ih =>
    simp only [exceptions,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    rw [eq_comm (a := j) (b := i)]

theorem covered {rad : List ℕ} {rs : List Rule} {words bad : List ℕ}
    (table : coverage rad rs words ||| exceptions bad = Slice.ones rad)
    (d : ℕ → ℕ) (O : Outside) (zero : O.first 0=0) (ok : Slice.Ok rad d)
    (reads : ∀ r ∈ rs, r.Reads rad d O) (clear : Slice.enc rad d ∉ bad) :
    ∃ c, ∀ r ∈ rs, r.Fits c O := by
  have existsBit := congrArg (fun m : ℕ => m.testBit (Slice.enc rad d)) table
  rw [Nat.testBit_or,Slice.ones_bit ok,Bool.or_eq_true] at existsBit
  have live := existsBit.resolve_right (fun hit => clear ((exception_bit ..).1 hit))
  clear existsBit table
  induction words with
  | nil => simp [coverage] at live
  | cons w ws ih =>
    rw [coverage,Nat.testBit_or,Bool.or_eq_true] at live
    exact live.elim (fun here => ⟨_,(row_bit zero ok _ rs reads).1 here⟩) ih

end Seven.GateTable
