module

public import Draft.Certificates.PaleySpokes

@[expose] public section

namespace Seven

namespace SpokeProof

local instance : DecidableRel paley := fun a b => by
  unfold paley
  infer_instance

local instance (s : Bool) (a b : Fin 7) : Decidable (incident s a b) := by
  cases s <;> change Decidable (paley _ _) <;> infer_instance

private def bit (m : Fin 8) (i : Fin 3) : Bool := m.val.testBit i.val

private def scale : Fin 3 → Fin 7 := ![1, 2, 4]

private def offset (s : Bool) (j : Fin 3) : Fin 7 := if s then -scale j else scale j

private def affine (code : ℕ) (x : Fin 7) : Fin 7 :=
  scale (Fin.ofNat 3 (code / 7)) * x + Fin.ofNat 7 code

private def code (b c : Fin 7) (s : Fin 8) (u v w : Fin 3) : ℕ :=
  (SpokeCertificate.witnesses b c s >>> (5 * (9 * u.val + 3 * v.val + w.val))) % 32

private theorem encode : ∀ signs : Fin 3 → Bool, ∃ m : Fin 8, ∀ i, bit m i = signs i := by
  decide +kernel

private theorem decompose : ∀ (s : Bool) (x c : Fin 7),
    incident s x c → ∃ j, x = offset s j + c := by
  decide +kernel

private theorem translated : ∀ (s : Bool) (x y c : Fin 7),
    incident s x y → incident s (x + c) (y + c) := by
  decide +kernel

private theorem scaled : ∀ (j : Fin 3) (x y : Fin 7),
    paley x y → paley (scale j * x) (scale j * y) := by
  decide +kernel

private theorem translatedArc (x y c : Fin 7) (h : paley x y) : paley (x + c) (y + c) :=
  translated true x y c h

private theorem affineArc (d : ℕ) (x y : Fin 7) (h : paley x y) :
    paley (affine d x) (affine d y) :=
  translatedArc _ _ _ (scaled _ _ _ h)

private def checked (b c : Fin 7) (s : Fin 8) (u v w : Fin 3) : Bool :=
  decide (∀ i : Fin 3, incident (bit s i)
    (offset (bit (SpokeCertificate.star b c s) i) (![u, v, w] i))
    (affine (code b c s u v w) (![0, b, c] i)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem allChecked : ∀ (b c : Fin 7) (s : Fin 8) (u v w : Fin 3),
    checked b c s u v w = true := by
  intro b c
  fin_cases b <;> fin_cases c <;> decide +kernel

private theorem correct (b c : Fin 7) (s : Fin 8) (u v w : Fin 3) (i : Fin 3) :
    incident (bit s i) (offset (bit (SpokeCertificate.star b c s) i) (![u, v, w] i))
      (affine (code b c s u v w) (![0, b, c] i)) := by
  have h := allChecked b c s u v w
  unfold checked at h
  exact of_decide_eq_true h i

end SpokeProof

open SpokeProof in
/-- A single Paley colouring of three ports supplies every exterior triple admitted
by a suitable oriented star, after applying an automorphism to the piece. -/
theorem paley_spokes (ports : Fin 3 → Fin 7) (signs : Fin 3 → Bool) :
    ∃ star : Fin 3 → Bool, ∀ (outer : Fin 3 → Fin 7) (center : Fin 7),
      (∀ i, incident (star i) (outer i) center) →
      ∃ f : Fin 7 → Fin 7, (∀ a b, paley a b → paley (f a) (f b)) ∧
        ∀ i, incident (signs i) (outer i) (f (ports i)) := by
  obtain ⟨m, hm⟩ := encode signs
  let b := ports 1 - ports 0
  let c := ports 2 - ports 0
  let mask := SpokeCertificate.star b c m
  refine ⟨bit mask, fun outer center h => ?_⟩
  choose j hj using fun i => decompose (bit mask i) (outer i) center (h i)
  let d := code b c m (j 0) (j 1) (j 2)
  refine ⟨fun x => affine d (x - ports 0) + center, ?_, ?_⟩
  · intro x y hxy
    apply translatedArc
    apply affineArc
    simpa only [sub_eq_add_neg] using translatedArc x y (-(ports 0)) hxy
  · have hs : ∀ i : Fin 3, ![j 0, j 1, j 2] i = j i := by
      intro i
      fin_cases i <;> rfl
    have hp : ∀ i : Fin 3, ![0, b, c] i = ports i - ports 0 := by
      intro i
      fin_cases i
      · exact (sub_self (ports 0)).symm
      · rfl
      · rfl
    intro i
    rw [← hm i, hj i]
    apply translated
    have hrow := correct b c m (j 0) (j 1) (j 2) i
    simpa only [hs i, hp i] using hrow

end Seven
