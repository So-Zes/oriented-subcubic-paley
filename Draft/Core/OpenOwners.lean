module

public import Draft.Core.MoveWords

@[expose] public section

/-! # The exact free variables of the physical open word

Converted arms are covered by their retained pin and their residual
mark. An unconverted ordinary arm is marked. Thus uncovered arms
belong exactly to unconverted paired moves or to shared contacts
outside the move list.
-/

namespace Seven.LegMove

open Finset

theorem receipt {a : ℕ} (m : LegMove) (mode : Option Bool) (ha : a ∈ m.arms) :
    (∃ c, m.residual mode=some c ∧ c.arm=a) ∨ (∃ s, mode=some s ∧ (m.pin s).middle=a) ∨
      (mode=none ∧ m.first≠m.last) := by
  simp only [arms,mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl <;> by_cases one : m.first=m.last
  all_goals cases mode with
    | none => simp [residual,one]
    | some s => cases s <;> simp [residual,pin,one]

end Seven.LegMove

namespace Seven.MoveFamily.Choices

open Finset PathWord

variable {G : ArcPin.ArcSet} {K V A : Finset ℕ} (T : MoveCatalog G K V A) {ps : List ArcPin}
    (C : T.family.Choices ps)

theorem open_iff {a : ℕ} : a ∈ C.openVariables ↔ a ∈ A ∧
    ∀ m ∈ T.family.moves, a ∈ m.arms → C.mode m=none ∧ m.first≠m.last := by
  classical
  constructor
  · intro hv
    obtain ⟨on,missing⟩ := mem_sdiff.1 hv
    refine ⟨on,?_⟩
    intro m hm ha
    rcases m.receipt (C.mode m) ha with ⟨r,h,eq⟩ | ⟨s,h,eq⟩ | open'
    · exact False.elim (missing (mem_union_left _ (eq ▸ mem_image_of_mem MarkNames.arm (C.mem_marks.2 ⟨m,hm,h⟩))))
    · exact False.elim (missing (mem_union_right _ (eq ▸ mem_image_of_mem ArcPin.middle (List.mem_toFinset.2 (C.selected m hm s h)))))
    · exact open'
  · rintro ⟨on,open'⟩
    refine mem_sdiff.2 ⟨on,?_⟩
    intro covered
    rcases mem_union.1 covered with mark | pinned
    · obtain ⟨c,hc,eq⟩ := mem_image.1 mark
      obtain ⟨m,hm,hit⟩ := C.mem_marks.1 hc
      have inner : c.arm ∈ m.arms := by
        cases mode : C.mode m with
        | none =>
          by_cases h : m.first=m.last <;> simp [LegMove.residual,mode,h] at hit
          subst c
          simp [LegMove.arms,h]
        | some s =>
          by_cases h : m.first=m.last
          · simp [LegMove.residual,mode,h] at hit
          · cases s <;> simp [LegMove.residual,mode,h] at hit <;> subst c <;> simp [LegMove.arms]
      obtain ⟨none,pair⟩ := open' m hm (eq ▸ inner)
      simp [LegMove.residual,none,pair] at hit
    · obtain ⟨p,hp,eq⟩ := mem_image.1 pinned
      obtain ⟨m,hm,s,hit,rfl⟩ := C.all p (List.mem_toFinset.1 hp)
      have none := (open' m hm (eq ▸ m.pin_arm s)).1
      rw [none] at hit
      contradiction

theorem unconverted {m : LegMove} (hm : m ∈ T.family.moves) (pair : m.first≠m.last) (none : C.mode m=none)
    {a : ℕ} (ha : a ∈ m.arms) : a ∈ C.openVariables := by
  have key := (T.names m hm).1
  have marked := (ArmZone.mem_keys.1 key).resolve_left (fun e => pair e.1)
  obtain ⟨_,f,l⟩ := mem_filter.1 marked
  have arm : a ∈ A := (mem_insert.1 ha).elim (fun h => h.symm ▸ f) (fun h => (mem_singleton.1 h).symm ▸ l)
  refine (C.open_iff T).2 ⟨arm,?_⟩
  intro n hn an
  have same := T.family.private_arms m hm n hn _ ha an
  exact same ▸ And.intro none pair

theorem open_shape (Z : ArmZone G K V A) {a : ℕ} (ha : a ∈ C.openVariables) :
    (∃ m ∈ T.family.moves, C.mode m=none ∧ m.first≠m.last ∧ a ∈ m.arms) ∨
    ∃ x ∈ V, ∃ y ∈ V, x≠y ∧ Nb G a x ∧ Nb G a y := by
  obtain ⟨on,types⟩ := (C.open_iff T).1 ha
  by_cases owned : ∃ m ∈ T.family.moves, a ∈ m.arms
  · obtain ⟨m,hm,hit⟩ := owned
    obtain ⟨none,pair⟩ := types m hm hit
    exact Or.inl ⟨m,hm,none,pair,hit⟩
  · have unused {e : ℕ × ℕ} (key : e ∈ ArmZone.keys G V A) : a≠e.1 ∧ a≠e.2 := by
      obtain ⟨m,hm,eq⟩ := T.complete e key
      subst e
      exact ⟨fun h => owned ⟨m,hm,mem_insert.2 (Or.inl h)⟩,
        fun h => owned ⟨m,hm,mem_insert.2 (Or.inr (mem_singleton.2 h))⟩⟩
    exact Or.inr (Z.unmarked on (fun single => (unused (ArmZone.mem_keys.2 (Or.inl ⟨rfl,single⟩) :
      (a,a) ∈ ArmZone.keys G V A)).1 rfl) (fun _ e => unused (ArmZone.mem_keys.2 (Or.inr e))))

end Seven.MoveFamily.Choices
