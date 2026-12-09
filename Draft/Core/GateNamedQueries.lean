module

public import Draft.Core.GateRepresentatives
public import Draft.Core.GateBoxes
public import Draft.Core.RequestTree
public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# Signed gate rows with several named requests

One tuple of mixed-radix digits gives a colour at each port. A physical
name identification forces equal readings. A table can exclude all
remaining exceptional tuples by a directed arc and disjoint inequalities.
-/

namespace Seven.GateTable

open NamedQuery Finset

variable {ks : List Kind}

def named (N : Names) (i : Slot ks) : ℕ := i.port.name N

def reading (i : Slot ks) (k : ℕ) : ℕ := i.port.read ks k

def Compatible (cls : Slot ks → Slot ks) (k : ℕ) : Prop := ∀ i, reading i k=reading (cls i) k

instance (cls : Slot ks → Slot ks) (k : ℕ) : Decidable (Compatible cls k) :=
  inferInstanceAs (Decidable (∀ i, reading i k=reading (cls i) k))

def AtQuery (q : Query (Slot ks)) (k : ℕ) : Prop :=
  (∀ e ∈ q.direct, Slice.Arc (reading e.1 k) (reading e.2 k)) ∧
    ∀ e ∈ q.ineq, reading e.1 k≠reading e.2 k

instance (q : Query (Slot ks)) (k : ℕ) : Decidable (AtQuery q k) := by unfold AtQuery; infer_instance

def clears (ks : List Kind) (bad : List ℕ) (signs : ℕ) (cls : Slot ks → Slot ks) (query : Query (Slot ks)) : Bool :=
  bad.all fun k => !signatureFits ks signs k || !(decide (Compatible cls k)) || !(decide (AtQuery query k))

def UsesReps (cls : Slot ks → Slot ks) (q : Query (Slot ks)) : Prop :=
  ∀ e ∈ q.direct ∪ q.ineq, cls e.1=e.1 ∧ cls e.2=e.2

instance (cls : Slot ks → Slot ks) (q : Query (Slot ks)) : Decidable (UsesReps cls q) := by
  unfold UsesReps
  infer_instance

private theorem read_normal (N : Names) (f : ℕ → Fin 7) (i : Slot ks) :
    reading i (Slice.enc (radices ks) (digits ks (N.normal f)))=(f (named N i)-f (N.first 0)).val := by
  rw [reading,i.port.read_enc i.proper (N.normal f) (N.normal_zero f)]
  unfold named
  cases i.port <;> rfl

theorem compatible_normal (N : Names) (f : ℕ → Fin 7) :
    Compatible (Representatives.rep (named N : Slot ks → ℕ)) (Slice.enc (radices ks) (digits ks (N.normal f))) := by
  intro i
  rw [read_normal,read_normal,Representatives.lookup (named N) i]

private theorem query_normal {q : Query (Slot ks)} (N : Names) (f : ℕ → Fin 7)
    (reps : UsesReps (Representatives.rep (named N)) q) (fit : q.Fits (f ∘ Representatives.place (named N))) :
    AtQuery q (Slice.enc (radices ks) (digits ks (N.normal f))) := by
  let names : Slot ks → ℕ := named N
  let z := f (N.first 0)
  have shift : Aut (fun u => u-z) := by simpa [sub_eq_add_neg] using (aut_affine 1 (Or.inl rfl) (-z))
  have fixed {a : Slot ks} (ha : Representatives.rep names a=a) : Representatives.place names a=names a := by
    simpa only [ha] using Representatives.place_rep names a
  constructor
  · intro e he
    obtain ⟨one,two⟩ := reps e (mem_union_left _ he)
    have raw := fit.1 e he
    change paley (f (Representatives.place names e.1)) (f (Representatives.place names e.2)) at raw
    rw [fixed one,fixed two] at raw
    rw [read_normal,read_normal]
    exact (palette_arc_iff ..).2 (shift.paley raw)
  · intro e he eq
    obtain ⟨one,two⟩ := reps e (mem_union_right _ he)
    apply fit.2 e he
    change f (Representatives.place names e.1)=f (Representatives.place names e.2)
    rw [fixed one,fixed two]
    rw [read_normal,read_normal] at eq
    have same : f (names e.1)-z=f (names e.2)-z := Fin.ext eq
    simpa using congrArg (fun u : Fin 7 => u+z) same

theorem clear_named {bad : List ℕ} {signs : ℕ} {q : Query (Slot ks)} (N : Names)
    (known : ∀ j < ks.length, ks[j]?≠some .run → signs.testBit j=N.toward j)
    (reps : UsesReps (Representatives.rep (named N)) q)
    (checked : clears ks bad signs (Representatives.rep (named N)) q=true)
    (f : ℕ → Fin 7) (fit : q.Fits (f ∘ Representatives.place (named N))) :
    Slice.enc (radices ks) (digits ks (N.normal f)) ∉ bad := by
  intro mem
  have h := List.all_eq_true.1 checked _ mem
  simp only [fits_signature (N.normal f) known,Bool.not_true,compatible_normal,decide_true,
    query_normal N f reps fit,Bool.false_or] at h
  exact Bool.false_ne_true h

/-- Transfer the abstract query to its physical representatives. -/
theorem Covers.named_certificate {T : GateShape} {rs : List Rule} {bad : List ℕ} {signs : ℕ}
    (cover : Covers ks rs bad) (N : Names) (listing : ∀ p ∈ T.pieces, ∃ r ∈ rs, Matches T.core N p r)
    (known : ∀ j < ks.length, ks[j]?≠some .run → signs.testBit j=N.toward j) (q : Query (Slot ks))
    (reps : UsesReps (Representatives.rep (named N)) q)
    (checked : clears ks bad signs (Representatives.rep (named N)) q=true) :
    T.Certificate (ren (Representatives.place (named N)) q.direct) (ren (Representatives.place (named N)) q.ineq) := by
  apply cover.physical N listing
  intro f dirn neq
  exact clear_named N known reps checked f ⟨fun _ he => dirn _ (map_mem_ren he),fun _ he => neq _ (map_mem_ren he)⟩

end Seven.GateTable
