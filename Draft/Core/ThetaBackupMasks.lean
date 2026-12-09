module

public import Draft.Core.ThetaFiveMasks

@[expose] public section

/-!
# Conditional spectra when two ports coincide

A repeated physical port has the same label in every exterior colouring.
Intersect the request mask with this equality before testing coverage.
-/

namespace Seven.Theta.FiveMasks
open NamedQuery

def equalMask (i j : Fin 5) := masks.full ^^^ masks.diff i j

theorem equal_hit {b : Boundary} (normal : b 0 = 0) {i j : Fin 5} (eq : b i = b j) :
    (equalMask i j).testBit (idx b) = true := by
  have h := encodes normal
  have off : (masks.diff i j).testBit (idx b) = false := by
    cases hit : (masks.diff i j).testBit (idx b)
    · rfl
    · exact ((h.diff i j).1 hit eq).elim
  simp only [equalMask,Nat.testBit_xor,h.full,off]
  rfl

def Backup (s : Fin 8) (t u : Fin 32) (i j : Fin 5) : Prop :=
  ∃ p : List (Query (Fin 5)), Playable (fun i j => ban i j = true) 7 ∅ p ∧
    p.all (onePair apart) = true ∧ ∀ b : Boundary, b i = b j → spectrum p b → ∃ a, Fits s t u a b

theorem make_backup {lib : LimbMasks.Library} {s t u i j} (p : List (Query (Fin 5)))
    (legal : legalCheck ban 7 ∅ p = true) (simple : p.all (onePair apart) = true)
    (included : (masks.plan p &&& equalMask i j) &&& ext lib s t u = masks.plan p &&& equalMask i j) :
    Backup s t u i j := by
  refine ⟨p,legalCheck_sound ban 7 ∅ p legal,simple,?_⟩
  intro b eq good
  let shifted (i : Fin 5) := b i + -b 0
  have normal : shifted 0 = 0 := add_neg_cancel _
  have same : shifted i = shifted j := congrArg (fun a => a + -b 0) eq
  have hit : (masks.plan p).testBit (idx shifted) = true :=
    (masks.plan_bit (encodes normal) p).2 (translate_spectrum good (-b 0))
  have both : (masks.plan p &&& equalMask i j).testBit (idx shifted) = true := by
    rw [Nat.testBit_and,hit,equal_hit normal same]; rfl
  obtain ⟨a,fit⟩ := labels_of_hit normal (BoundaryMasks.bit_of_cover included both)
  exact unshift fit

end Seven.Theta.FiveMasks
