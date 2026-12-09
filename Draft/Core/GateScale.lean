module

public import Draft.Core.GateCodeDigits

@[expose] public section

/-! # Multiplication by two on elementary gate colours and boundary words -/

namespace Seven.GateTable

def doubleColor (x : Fin 7) := 2*x

theorem double_three : ∀ x : Fin 7, doubleColor (doubleColor (doubleColor x))=x := by decide +kernel

def Outside.doubled (O : Outside) : Outside :=
  ⟨O.toward,fun i => doubleColor (O.first i),fun i => doubleColor (O.last i)⟩

theorem Outside.doubled_three (O : Outside) : O.doubled.doubled.doubled=O := by
  cases O with
  | mk s x y =>
    unfold doubled
    congr 1 <;> funext i <;> exact double_three _

theorem Rule.double_fit {r : Rule} {c : ℕ → Fin 7} {O : Outside} (fit : r.Fits c O) :
    r.Fits (fun i => doubleColor (c i)) O.doubled := by
  have a : Aut doubleColor := by
    intro x y edge
    simpa only [doubleColor,add_zero] using aut_affine 2 (Or.inr (Or.inl rfl)) 0 x y edge
  cases r with
  | direct => exact a.paley fit
  | port k x y j =>
    cases k with
    | tip =>
      change incident (O.toward j) (doubleColor (c x)) (doubleColor (O.first j))
      exact a.incident fit
    | mark =>
      obtain ⟨v,p,q,r⟩ := fit
      exact ⟨doubleColor v,a.paley p,a.paley q,a.incident r⟩
    | run =>
      obtain ⟨v,w,p,q,r,s,t⟩ := fit
      exact ⟨doubleColor v,doubleColor w,a.paley p,a.paley q,a.paley r,a.paley s,a.paley t⟩

def doubleDigit (k : Kind) (first : Bool) (d : ℕ) : ℕ :=
  if first && k != .run then d else
  if k=.run then 7*((2*(d/7))%7)+(2*(d%7))%7 else 7*(d/7)+(2*(d%7))%7

private def localDigit (k : Kind) (first : Bool) (s : Bool) (x y : Fin 7) : ℕ :=
  if first then (if k=.run then y.val else s.toNat) else (if k=.run then paired x y else signed s x)

private theorem double_local : ∀ (k : Kind) (first s : Bool) (x y : Fin 7),
    doubleDigit k first (localDigit k first s x y)=localDigit k first s (doubleColor x) (doubleColor y) := by
  intro k
  cases k <;> decide +kernel

theorem Kind.double_digit (k : Kind) (O : Outside) (j : ℕ) :
    doubleDigit k (decide (j=0)) (k.digit O j)=k.digit O.doubled j := by
  have h := double_local k (decide (j=0)) (O.toward j) (O.first j) (O.last j)
  by_cases first : j=0 <;> cases k <;> simpa [first,Kind.digit,localDigit,Outside.doubled] using h

def doubleCode (ks : List Kind) (w : ℕ) : ℕ :=
  let rad := radices ks
  Slice.enc rad (fun j => doubleDigit (ks.getD j .mark) (decide (j=0)) (fetch rad w j))

abbrev Outside.word (O : Outside) (ks : List Kind) := Slice.enc (radices ks) (digits ks O)

theorem Outside.double_code (O : Outside) (ks : List Kind) :
    doubleCode ks (O.word ks)=O.doubled.word ks := by
  apply encoded_agree
  intro j hj
  rw [fetch_enc (digits_ok ks O) hj]
  exact (ks.getD j .mark).double_digit O j

def signedOrbit (ks : List Kind) (bad : List ℕ) : List ℕ :=
  bad ++ bad.map (doubleCode ks) ++ bad.map (fun w => doubleCode ks (doubleCode ks w))

theorem Outside.orbit_clear {ks : List Kind} {bad : List ℕ} {O : Outside} (clear : O.word ks ∉ signedOrbit ks bad) :
    O.word ks ∉ bad ∧ O.doubled.word ks ∉ bad ∧ O.doubled.doubled.word ks ∉ bad := by
  refine ⟨fun h => clear (List.mem_append_left _ (List.mem_append_left _ h)),?_,?_⟩
  · intro h
    apply clear
    apply List.mem_append_right
    apply List.mem_map.2
    exact ⟨_,h,by rw [O.doubled.double_code,O.doubled.doubled.double_code,Outside.doubled_three]⟩
  · intro h
    apply clear
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_map.2
    exact ⟨_,h,by rw [O.doubled.doubled.double_code,Outside.doubled_three]⟩

end Seven.GateTable
