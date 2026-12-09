module

public import Draft.Core.SlotCounts

@[expose] public section

/-! # Transporting the physical slot counts to elementary pins

The chosen middle vertex determines its physical move. On admissible
positions the single slot of an internal tree vertex also determines it.
-/

namespace Seven.ChargeSlots

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X} (S : ChargeSlots F)

def pin (m : LegMove) := m.pin (S.keep m)
def elements := F.moves.image S.pin
noncomputable def forbiddenPins (r : PinRange) := (S.forbidden r).image S.pin
def runPins := (runs F).image S.pin

noncomputable def position (p : ArcPin) : ℕ := by
  classical
  exact if h : ∃ m ∈ F.moves, S.pin m=p then S.pos (Classical.choose h) else 0

theorem pin_position {m : LegMove} (hm : m ∈ F.moves) : S.position (S.pin m)=S.pos m := by
  classical
  have ex : ∃ n ∈ F.moves, S.pin n = S.pin m := ⟨m,hm,rfl⟩
  obtain ⟨hn,key⟩ := Classical.choose_spec ex
  have same := F.pin_inj S.keep hn hm key
  simp only [position,dite_eq_left ex,same]

theorem source {p : ArcPin} (hp : p ∈ S.elements) : ∃ m ∈ F.moves, S.pin m=p := mem_image.1 hp

theorem usable {p : ArcPin} {r : PinRange} (hp : p ∈ S.elements \ S.forbiddenPins r) :
    ∃ m ∈ F.moves, S.pin m=p ∧ r.Allows (S.pos m) := by
  classical
  obtain ⟨inside,free⟩ := mem_sdiff.1 hp
  obtain ⟨m,hm,rfl⟩ := S.source inside
  refine ⟨m,hm,rfl,?_⟩
  by_contra barred
  exact free (mem_image_of_mem _ (show m ∈ S.forbidden r from mem_filter.2 ⟨hm,barred⟩))

theorem forbidden_card (r : PinRange) : (S.forbiddenPins r).card=(S.forbidden r).card := by
  classical
  apply card_image_of_injOn
  exact (F.pin_inj S.keep).mono (filter_subset ..)

theorem run_count : S.runPins.card = (runs F).card := by
  apply card_image_of_injOn
  exact (F.pin_inj S.keep).mono (filter_subset ..)

theorem pin_same {p q : ArcPin} (hp : p ∈ S.elements) (hq : q ∈ S.elements)
    (same : p.middle=q.middle) : p=q := by
  obtain ⟨m,hm,rfl⟩ := S.source hp
  obtain ⟨t,ht,rfl⟩ := S.source hq
  have eq := F.keep_inj S.keep hm ht (by simpa only [pin,LegMove.middle_keep] using same)
  exact congrArg S.pin eq

theorem allows {p : ArcPin} {r : PinRange} (hp : p ∈ S.elements \ S.forbiddenPins r) :
    r.Allows (S.position p) := by
  obtain ⟨m,hm,rfl,ok⟩ := S.usable hp
  simpa only [S.pin_position hm] using ok

theorem unique_position {r : PinRange} (inside : ∀ i, r.Allows i → 0 < i ∧ i<S.length) :
    Set.InjOn S.position ↑(S.elements \ S.forbiddenPins r) := by
  intro p hp q hq eq
  obtain ⟨m,hm,rfl,ok⟩ := S.usable hp
  obtain ⟨t,ht,rfl,_⟩ := S.usable hq
  rw [S.pin_position hm,S.pin_position ht] at eq
  obtain ⟨pos,last⟩ := inside _ ok
  have one := card_le_one.1 (S.inner _ pos last)
  exact congrArg S.pin (F.keep_inj S.keep hm ht (one _ (S.used _ hm) _ (eq.symm ▸ S.used _ ht)))

end Seven.ChargeSlots
