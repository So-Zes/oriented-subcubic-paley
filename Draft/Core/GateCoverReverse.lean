module

public import Draft.Core.GateBoxes
public import Draft.Core.GateCodeDigits

@[expose] public section

/-! # Reversing a printed gate and its exceptional boundary words -/

namespace Seven.GateTable

def Rule.turned : Rule → Rule
  | .direct x y => .direct y x
  | .port .tip x y j => .port .tip x y j
  | .port k x y j => .port k y x j

def Outside.turned (ks : List Kind) (O : Outside) : Outside :=
  ⟨fun j => !(O.toward j),fun j => if ks[j]?=some .run then -O.last j else -O.first j,
    fun j => if ks[j]?=some .run then -O.first j else -O.last j⟩

theorem Outside.turned_twice (ks : List Kind) (O : Outside) : (O.turned ks).turned ks=O := by
  cases O with
  | mk s f l =>
    unfold turned
    congr 1
    · funext j; simp
    · funext j; by_cases run : ks[j]?=some .run <;> simp [run]
    · funext j; by_cases run : ks[j]?=some .run <;> simp [run]

theorem Rule.turned_fit {ks : List Kind} {r : Rule} {c : ℕ → Fin 7} {O : Outside}
    (tag : r.tagged ks=true) (fit : r.Fits c (O.turned ks)) : r.turned.Fits (fun i => -c i) O := by
  cases r with
  | direct x y => exact paley_neg.2 fit
  | port k x y j =>
    have atSlot : ks[j]?=some k := beq_iff_eq.1 tag
    cases k with
    | tip =>
      change incident ((O.turned ks).toward j) (c x) ((O.turned ks).first j) at fit
      change incident (O.toward j) (-c x) (O.first j)
      have known : incident (!(O.toward j)) (c x) (-O.first j) := by simpa [Outside.turned,atSlot] using fit
      simpa only [neg_neg] using (incident_neg (s:=O.toward j)).2 known
    | mark =>
      obtain ⟨a,left,right,spoke⟩ := fit
      have known : incident (!(O.toward j)) a (-O.first j) := by simpa [Outside.turned,atSlot] using spoke
      exact ⟨-a,paley_neg.2 right,paley_neg.2 left,by simpa only [neg_neg] using (incident_neg (s:=O.toward j)).2 known⟩
    | run =>
      obtain ⟨a,b,left,middle,right,first,last⟩ := fit
      have one : paley a (-O.last j) := by simpa [Outside.turned,atSlot] using first
      have two : paley (-O.first j) b := by simpa [Outside.turned,atSlot] using last
      exact ⟨-b,-a,paley_neg.2 right,paley_neg.2 middle,paley_neg.2 left,
        by simpa only [neg_neg] using paley_neg.2 two,by simpa only [neg_neg] using paley_neg.2 one⟩

def turnedDigit (first : Bool) (k : Kind) (v : ℕ) : ℕ :=
  let negColor (a : ℕ) := (-(Fin.ofNat 7 a)).val
  if first then 1-v else if k=.run then 7*negColor (v%7)+negColor (v/7) else 7*(1-v/7)+negColor (v%7)

private def rawDigit (first : Bool) (k : Kind) (s : Bool) (x y : Fin 7) : ℕ :=
  if first then (if k=.run then y.val else s.toNat) else (if k=.run then paired x y else signed s x)

private theorem digit_formula (k : Kind) : ∀ (f : Bool) (x y : Fin 7) (s : Bool), (f=true → k≠.run) →
    turnedDigit f k (rawDigit f k s x y)=rawDigit f k (!s) (if k=.run then -y else -x) (if k=.run then -x else -y) := by
  cases k <;> decide +kernel

private theorem turned_digit {ks : List Kind} {k : Kind} {j : ℕ} (tag : ks[j]?=some k)
    (first : ks[0]?≠some .run) (O : Outside) :
    turnedDigit (decide (j=0)) k (k.digit O j)=k.digit (O.turned ks) j := by
  have proper : decide (j=0)=true → k≠.run := by
    intro zero eq
    obtain rfl := of_decide_eq_true zero
    exact first (eq ▸ tag)
  have formula := digit_formula k (decide (j=0)) (O.first j) (O.last j) (O.toward j) proper
  by_cases z : j=0
  · subst j
    cases k with
    | run => exact (first tag).elim
    | tip | mark => simpa [rawDigit,Kind.digit,Outside.turned,tag] using formula
  · cases k <;> simpa [z,rawDigit,Kind.digit,Outside.turned,tag] using formula

def turnedCode (ks : List Kind) (w : ℕ) : ℕ :=
  let rad := radices ks
  Slice.enc rad (fun j => turnedDigit (decide (j=0)) (ks.getD j .mark) (fetch rad w j))

theorem turned_code {ks : List Kind} (first : ks[0]?≠some .run) (O : Outside) :
    turnedCode ks (Slice.enc (radices ks) (digits ks O))=Slice.enc (radices ks) (digits ks (O.turned ks)) := by
  apply encoded_agree
  intro j hj
  have bound : j < ks.length := by simpa [radices] using hj
  have tag := List.getElem?_eq_getElem bound
  rw [fetch_enc (digits_ok ks O) hj]
  simpa only [digits,List.getD_eq_getElem?_getD,tag,Option.getD_some] using turned_digit tag first O

/-- The first single slot remains normalized after negating the entire palette. -/
theorem Covers.turned {ks : List Kind} {rs : List Rule} {bad : List ℕ} (cover : Covers ks rs bad)
    (first : ks[0]?≠some .run) (tags : rs.all (Rule.tagged ks)=true) :
    Covers ks (rs.map Rule.turned) (bad.map (turnedCode ks)) := by
  intro O zero clear
  have norm : (O.turned ks).first 0=0 := by simp [Outside.turned,first,zero]
  have away : Slice.enc (radices ks) (digits ks (O.turned ks)) ∉ bad := by
    intro mem
    have step := List.mem_map_of_mem (f:=turnedCode ks) mem
    rw [turned_code first,(Outside.turned_twice ks O)] at step
    exact clear step
  obtain ⟨f,fit⟩ := cover (O.turned ks) norm away
  refine ⟨fun i => -f i,?_⟩
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hr
  exact p.turned_fit (List.all_eq_true.1 tags p hp) (fit p hp)

end Seven.GateTable
