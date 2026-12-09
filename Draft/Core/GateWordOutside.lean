module

public import Draft.Core.GateCodeDigits

@[expose] public section

/-! # Recovering every used exterior coordinate from a normalized gate word -/

namespace Seven.GateTable

def readOutside (ks : List Kind) (w : ℕ) : Outside :=
  ⟨fun j => readSign j (fetch (radices ks) w j),
   fun j => Fin.ofNat 7 ((Port.first j).read ks w),
   fun j => Fin.ofNat 7 ((Port.last j).read ks w)⟩

/-- A run reads two colours; an ordinary port reads one colour and one sense. -/
structure Outside.Agrees (ks : List Kind) (U V : Outside) : Prop where
  first : ∀ j < ks.length, U.first j=V.first j
  last : ∀ j, ks[j]?=some .run → U.last j=V.last j
  toward : ∀ j < ks.length, ks[j]?≠some .run → U.toward j=V.toward j

private theorem fin_value (x : Fin 7) : Fin.ofNat 7 x.val=x := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt

theorem readOutside_agrees (ks : List Kind) (O : Outside) (zero : O.first 0=0) :
    (readOutside ks (Slice.enc (radices ks) (digits ks O))).Agrees ks O := by
  constructor
  · intro j hj
    change Fin.ofNat 7 ((Port.first j).read ks _)=O.first j
    rw [Port.read_enc _ (show (Port.first j).Proper ks from hj) O zero]
    exact fin_value _
  · intro j run
    change Fin.ofNat 7 ((Port.last j).read ks _)=O.last j
    rw [Port.read_enc _ (show (Port.last j).Proper ks from run) O zero]
    exact fin_value _
  · intro j hj single
    change readSign j (fetch (radices ks) _ j)=O.toward j
    rw [fetch_enc (digits_ok ks O) (by simpa [radices] using hj)]
    have spec := List.getElem?_eq_getElem hj
    have reg : ks[j]≠.run := fun e => single (spec.trans (congrArg some e))
    simp only [digits,List.getD_eq_getElem?_getD,spec,Option.getD_some]
    exact Kind.read_sign reg O j

private theorem same_digit {U V : Outside} (j : ℕ) (k : Kind) (a : U.first j=V.first j)
    (b : k=.run → U.last j=V.last j) (s : k≠.run → U.toward j=V.toward j) :
    k.digit U j=k.digit V j := by
  cases k with
  | tip => simp only [Kind.digit,reduceCtorEq,ite_false,a,s (by decide : Kind.tip≠.run)]
  | mark => simp only [Kind.digit,reduceCtorEq,ite_false,a,s (by decide : Kind.mark≠.run)]
  | run => simp only [Kind.digit,ite_true,a,b rfl]

theorem Outside.Agrees.encoded {ks : List Kind} {U V : Outside} (h : U.Agrees ks V) :
    Slice.enc (radices ks) (digits ks U)=Slice.enc (radices ks) (digits ks V) := by
  apply encoded_agree
  intro j hj
  have inK : j < ks.length := by simpa [radices] using hj
  have atJ := List.getElem?_eq_getElem inK
  simp only [digits,List.getD_eq_getElem?_getD,atJ,Option.getD_some]
  exact same_digit j ks[j] (h.first j inK) (fun pair => h.last j (atJ.trans (congrArg some pair)))
    (fun single => h.toward j inK (fun pair => single (Option.some.inj (atJ.symm.trans pair))))

end Seven.GateTable
