module

public import Draft.Core.NumberedGate
public import Draft.Core.GatePatch
public import Draft.Parts.Arcs.Labels

@[expose] public section

/-!
# Reading a numbered gate on possibly coincident physical ports

The central vertex index only has to recover the endpoints in each printed
piece. Several exterior labels can have the same physical name. Translation
puts the first such label at zero before invoking a checked row.
-/

namespace Seven.GateTable

open Finset

def Kind.base (j : ℕ) (k : Kind) : ℕ :=
  if j=0 then (if k=.run then 7 else 2) else (if k=.run then 49 else 14)

theorem Kind.digit_lt (k : Kind) (O : Outside) (j : ℕ) : k.digit O j < k.base j := by
  have a := (O.first j).isLt
  have b := (O.last j).isLt
  have sign := (O.toward j).toNat_lt
  by_cases zero : j=0
  · subst j
    cases k <;> simp [digit,base] <;> omega
  · cases k <;> simp [digit,base,zero,paired,signed] <;> omega

def radices (ks : List Kind) : List ℕ :=
  List.ofFn fun j : Fin ks.length => ks[j.val].base j.val

def digits (ks : List Kind) (O : Outside) (j : ℕ) : ℕ :=
  (ks.getD j .mark).digit O j

theorem digits_ok (ks : List Kind) (O : Outside) : Slice.Ok (radices ks) (digits ks O) := by
  intro j hj
  have h : j < ks.length := by simpa [radices] using hj
  simpa [digits,radices,List.getD_eq_getElem?_getD,h] using ks[j].digit_lt O j

def Rule.tagged (ks : List Kind) : Rule → Bool
  | .direct .. => true
  | .port k _ _ j => ks[j]? == some k

theorem Rule.reads_of_tagged {ks : List Kind} {r : Rule} (tag : r.tagged ks = true) (O : Outside) :
    r.Reads (radices ks) (digits ks O) O := by
  cases r with
  | direct x y => trivial
  | port k x y j =>
    have atIndex : ks[j]? = some k := beq_iff_eq.1 tag
    obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.1 atIndex
    exact ⟨by simpa [radices] using h,by simp [digits,List.getD_eq_getElem?_getD,atIndex]⟩

/-- The physical sites named by the index of a boundary rule. -/
structure Names where
  index : ℕ → ℕ
  first : ℕ → ℕ
  last : ℕ → ℕ
  toward : ℕ → Bool

def Names.outer (N : Names) (f : ℕ → Fin 7) : Outside :=
  ⟨N.toward,f ∘ N.first,f ∘ N.last⟩

def Names.normal (N : Names) (f : ℕ → Fin 7) : Outside :=
  N.outer fun x => f x - f (N.first 0)

theorem Names.normal_zero (N : Names) (f : ℕ → Fin 7) : (N.normal f).first 0 = 0 := by
  simp [normal,outer]

/-- The actual names and signed incidences represented by a numbered row. -/
inductive Matches (core : Finset ℕ) (N : Names) : GatePiece → Rule → Prop
  | direct (u v) (hu : u ∈ core) (hv : v ∈ core) :
    Matches core N (.direct u v) (.direct (N.index u) (N.index v))
  | tip (z j) (hz : z ∈ core) (off : N.first j ∉ core) :
    Matches core N (.tip z (N.first j) (N.toward j)) (.port .tip (N.index z) (N.index z) j)
  | mark (q a r j) (hq : q ∈ core) (hr : r ∈ core) (off : N.first j ∉ core) :
    Matches core N (.mark q a r (N.first j) (N.toward j)) (.port .mark (N.index r) (N.index q) j)
  | run (q a b r j) (hq : q ∈ core) (hr : r ∈ core) (one : N.first j ∉ core) (two : N.last j ∉ core) :
    Matches core N (.run q a b r (N.first j) (N.last j)) (.port .run (N.index r) (N.index q) j)

theorem Matches.fits {T : GateShape} {N : Names} {p : GatePiece} {r : Rule}
    (m : Matches T.core N p r) (f c : ℕ → Fin 7) (h : r.Fits c (N.normal f)) :
    p.Fits (T.shared f (fun v => c (N.index v) + f (N.first 0))) := by
  let z := f (N.first 0)
  have shift : Aut (fun x => x+z) := by simpa using (aut_affine 1 (Or.inl rfl) z)
  cases m with
  | direct u v hu hv =>
    simpa [GatePiece.Fits,GateShape.shared,hu,hv,z] using shift.paley h
  | tip w j hw off =>
    have translated := shift.incident h
    simpa [GatePiece.Fits,GateShape.shared,hw,off,Names.normal,Names.outer,z] using translated
  | mark q a r j hq hr off =>
    obtain ⟨b,first,last,near⟩ := h
    refine ⟨b+z,?_,?_,?_⟩
    · simpa [GateShape.shared,hq,z] using shift.paley first
    · simpa [GateShape.shared,hr,z] using shift.paley last
    · simpa [GateShape.shared,off,Names.normal,Names.outer,z] using shift.incident near
  | run q a b r j hq hr one two =>
    obtain ⟨u,v,qa,ab,br,au,vb⟩ := h
    refine ⟨u+z,v+z,?_,shift.paley ab,?_,?_,?_⟩
    · simpa [GateShape.shared,hq,z] using shift.paley qa
    · simpa [GateShape.shared,hr,z] using shift.paley br
    · simpa [GateShape.shared,one,Names.normal,Names.outer,z] using shift.paley au
    · simpa [GateShape.shared,two,Names.normal,Names.outer,z] using shift.paley vb

/-- The central cover and its explicit exceptional boundary rows imply the
certificate used by the graph reduction for the actual request sets. -/
theorem physical_row {T : GateShape} {D R : ArcPin.ArcSet} {ks : List Kind} {rs : List Rule}
    {words bad : List ℕ} (N : Names) (listing : ∀ p ∈ T.pieces, ∃ r ∈ rs, Matches T.core N p r)
    (tags : rs.all (Rule.tagged ks) = true)
    (table : coverage (radices ks) rs words ||| exceptions bad = Slice.ones (radices ks))
    (clear : ∀ f : ℕ → Fin 7, QMap D f → (∀ e ∈ R, f e.1 ≠ f e.2) →
      Slice.enc (radices ks) (digits ks (N.normal f)) ∉ bad) : T.Certificate D R := by
  intro f directed unequal
  let O := N.normal f
  obtain ⟨c,good⟩ := covered table (digits ks O) O (N.normal_zero f) (digits_ok ks O)
    (fun r hr => r.reads_of_tagged (List.all_eq_true.1 tags r hr) O) (clear f directed unequal)
  exact ⟨_,fun p hp => by obtain ⟨r,hr,found⟩ := listing p hp; exact found.fits f c (good r hr)⟩

end Seven.GateTable
