module

public import Draft.Core.GateSinglePlan

@[expose] public section

/-!
# Reading an elementary request once for each exceptional word

The signs of a paired run are prescribed by its direction. Only the
ordinary and tip cells contribute to the signature used by the request
list. All compatible words therefore consult the same entry.
-/

namespace Seven.GateTable.SparsePlan

open Finset NamedQuery

/-- Leave the unused bits at run sites zero. -/
def key (ks : List Kind) (bits : ℕ → Bool) : ℕ :=
  ((List.range ks.length).map fun j =>
    if ks[j]?=some .run then 0 else if bits j then 2^j else 0).sum

def wordKey (ks : List Kind) (w : ℕ) : ℕ :=
  key ks fun j => readSign j (fetch (radices ks) w j)

theorem key_eq {ks : List Kind} {w s : ℕ} (fit : signatureFits ks s w=true) :
    wordKey ks w=key ks s.testBit := by
  unfold wordKey key
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  by_cases run : ks[j]?=some .run
  · simp only [run,ite_true]
  · have sign : readSign j (fetch (radices ks) w j)=s.testBit j := by
      have known := List.all_eq_true.1 fit j hj
      simpa [run] using known
    simp only [sign]

inductive Request (ks : List Kind) where
  | empty
  | ask (a b : Slot ks) (directed : Bool)

def pair (ks : List Kind) (i j : ℕ) (directed : Bool) : Request ks :=
  if hi : i < (portList ks).length then
    if hj : j < (portList ks).length then .ask ⟨i,hi⟩ ⟨j,hj⟩ directed else .empty
  else .empty

def decode (ks : List Kind) (code : ℕ) : Request ks :=
  match SinglePlan.unpack code with
  | .empty => .empty
  | .arc i j => pair ks i j true
  | .different i j => pair ks i j false

def legal (P : Stencil) : Request P.kinds → Bool
  | .empty => true
  | .ask a b true =>
      let G := skeleton P.edges.toFinset P.state
      let u := a.port.neighbour P
      let v := b.port.neighbour P
      SinglePlan.adjacent G u v
  | .ask a b false =>
      SinglePlan.close (skeleton P.edges.toFinset P.state) (a.port.neighbour P) (b.port.neighbour P)

def denied {ks : List Kind} (w : ℕ) : Request ks → Bool
  | .empty => false
  | .ask a b true => !Slice.arcT.testBit (7*reading a w + reading b w)
  | .ask a b false => reading a w == reading b w

private theorem request {P : Stencil} {bad : List ℕ} {s : ℕ} (q : Request P.kinds)
    (ok : legal P q=true) (all : ∀ w ∈ bad, signatureFits P.kinds s w=true → denied w q=true)
    (live : ∃ w ∈ bad, signatureFits P.kinds s w=true) : SingleRequest P bad s := by
  cases q with
  | empty =>
    obtain ⟨w,hw,fit⟩ := live
    exact (Bool.noConfusion (all w hw fit) : False).elim
  | ask a b dir =>
    cases dir with
    | true =>
      have edge : (a.port.neighbour P,b.port.neighbour P) ∈ skeleton P.edges.toFinset P.state ∨
          (b.port.neighbour P,a.port.neighbour P) ∈ skeleton P.edges.toFinset P.state := SinglePlan.adjacent_sound ok
      refine .basic (.short a.port b.port a.proper b.proper edge (List.all_eq_true.2 ?_))
      intro w hw
      by_cases fit : signatureFits P.kinds s w=true
      · rw [fit,Bool.not_true,Bool.false_or]
        exact all w hw fit
      · simp [Bool.eq_false_iff.2 fit]
    | false =>
      refine .different a b (SinglePlan.close_sound ok) (List.all_eq_true.2 ?_)
      intro w hw
      by_cases fit : signatureFits P.kinds s w=true
      · rw [fit,Bool.not_true,Bool.false_or]
        exact all w hw fit
      · simp [Bool.eq_false_iff.2 fit]

def sound (P : Stencil) (codes : Array ℕ) : Bool :=
  codes.all fun n => legal P (decode P.kinds n)

def points (ks : List Kind) (codes : Array ℕ) (bad : List ℕ) : Bool :=
  bad.all fun w => denied w (decode ks codes[wordKey ks w]!)

/-- Read one sign vector using the exceptions that can occur with those directions. -/
theorem request_on {P : Stencil} {bad enabled : List ℕ} {s : ℕ} (codes : Array ℕ)
    (valid : sound P codes=true) (checked : points P.kinds codes enabled=true)
    (includeWord : ∀ w ∈ bad, signatureFits P.kinds s w=true → w ∈ enabled)
    (live : ∃ w ∈ bad, signatureFits P.kinds s w=true) : SingleRequest P bad s := by
  let i := key P.kinds s.testBit
  apply request (decode P.kinds codes[i]!) _ _ live
  · by_cases hi : i < codes.size
    · rw [getElem!_pos codes i hi]
      exact Array.all_eq_true.1 valid i hi
    · rw [getElem!_neg codes i hi]
      rfl
  · intro w hw fits
    have yes := List.all_eq_true.1 checked w (includeWord w hw fits)
    change denied w (decode P.kinds codes[wordKey P.kinds w]!)=true at yes
    rw [key_eq fits] at yes
    exact yes

/-- Every bad word is checked once against its single requested relation. -/
theorem bank {P : Stencil} {bad : List ℕ} (cover : Covers P.kinds P.rules bad) (codes : Array ℕ)
    (valid : sound P codes=true) (checked : points P.kinds codes bad=true) : P.NamedBank :=
  Stencil.NamedBank.single cover fun _ => request_on codes valid checked (fun _ hw _ => hw)

/-- One signed request can rule out all listed exceptions, for every direction and name pattern. -/
theorem bank_fixed {P : Stencil} {bad : List ℕ} (cover : Covers P.kinds P.rules bad) (code : ℕ)
    (valid : legal P (decode P.kinds code)=true)
    (checked : bad.all (fun w => denied w (decode P.kinds code))=true) : P.NamedBank :=
  Stencil.NamedBank.single cover fun _ => request (decode P.kinds code) valid
    (fun w hw _ => List.all_eq_true.1 checked w hw)

def regularWords (ks : List Kind) (rare bad : List ℕ) : List ℕ :=
  bad.filter fun w => !rare.contains (wordKey ks w)

theorem mem_regular {ks : List Kind} {rare bad : List ℕ} {w s : ℕ}
    (outside : key ks s.testBit ∉ rare) (member : w ∈ bad) (fits : signatureFits ks s w=true) :
    w ∈ regularWords ks rare bad := by
  simp [regularWords,member,key_eq fits,outside]

end Seven.GateTable.SparsePlan
