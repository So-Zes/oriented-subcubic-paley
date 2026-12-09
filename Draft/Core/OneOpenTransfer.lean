module

public import Draft.Core.OneOpenWords
public import Draft.Core.OpenFront

@[expose] public section

/-!
# Passing one-open states to the actual signed path

A successful terminal colour specifies a compatible open arm colour. At
a run it also supplies the colour of the second arm. With these colours
fixed the ordinary interior letters can be propagated along the original
path, preserving all exterior labels.
-/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.OneOpen

open Finset CleanWindow PathWord

theorem follow {L : ℕ → PathWord.Colours} {t : Bool} {xs : List (ℕ × Bool)} {ls : List Letter}
    (reads : Reads L t xs ls) (U : Front) (j : Slot) (B : PathWord.Colours) (start : U j ⊆ B) :
    (scan t U ls).2 j ⊆ OpenWord.front L xs B := by
  induction xs generalizing ls t U B with
  | nil => cases ls with | nil => exact start | cons _ _ => exact reads.elim
  | cons h xs ih =>
    obtain ⟨v,sg⟩ := h
    cases ls with
    | nil => exact reads.elim
    | cons l ls =>
      obtain ⟨rfl,allowed,rest⟩ := reads
      apply ih rest (advance t l U) (PathWord.spread (!t) (B ∩ L v))
      intro x hit
      obtain ⟨a,permitted,arc⟩ := mem_spread.1 hit
      obtain ⟨front,letter⟩ := mem_inter.1 permitted
      exact mem_spread.2 ⟨a,mem_inter.2 ⟨start front,allowed letter⟩,arc⟩

/-- The exterior and the physical open-arm colour assignments are shared
by the initial, interior and terminal contacts of this particular word. -/
def Placed (W : OpenWord) (f : ℕ → CleanWindow.Colour) (first : ℕ) (t : Bool) (M : PathWord.Colours)
    (xs : List (ℕ × Bool)) (ls : List Letter) (j : Slot) (x : CleanWindow.Colour) : Prop :=
  ∃ a : ℕ → CleanWindow.Colour, (∀ b, b ∉ W.openArms → a b = f b) ∧ QMap W.links a ∧
    PathWord.row true (arm j) ∩ M ⊆ W.palette a first ∧ Reads (W.palette a) t xs ls ∧ x ∈ W.palette a W.last

private theorem apply_placement {W : OpenWord} {f : ℕ → CleanWindow.Colour} {first : ℕ} {t : Bool}
    {M : PathWord.Colours} {xs : List (ℕ × Bool)} {ls : List Letter} {j : Slot} {x : CleanWindow.Colour}
    (path : W.path = (first,t) :: xs) (atEnd : x ∈ (scan t (start t M) ls).2 j)
    (place : Placed W f first t M xs ls j x) :
    ∃ a, (∀ b, b ∉ W.openArms → a b = f b) ∧ QMap W.links a ∧
      (OpenWord.front (W.palette a) W.path univ ∩ W.palette a W.last).Nonempty := by
  obtain ⟨a,stays,links,init,reads,finish⟩ := place
  refine ⟨a,stays,links,x,mem_inter.2 ⟨?_,finish⟩⟩
  rw [path,OpenWord.front]
  apply follow reads (start t M) j _ _ atEnd
  intro y hy
  obtain ⟨z,zIn,edge⟩ := mem_spread.1 hy
  exact mem_spread.2 ⟨z,mem_inter.2 ⟨mem_univ _,init zIn⟩,edge⟩

/-- The D-arm case of a full path. The physical cover need only handle
auxiliary colours respecting the last D-arm incidence and its other mark. -/
theorem shared_transfer [OneOpen.Tables scalarRows] {W : OpenWord} {f : ℕ → CleanWindow.Colour} {first : ℕ} {t : Bool}
    {M E : PathWord.Colours} {xs : List (ℕ × Bool)} {ls : List Letter}
    (path : W.path = (first,t) :: xs) (m : M.card = 5) (e : E.card = 5) (legal : Legal false ls)
    (lastType : (scan t (start t M) ls).1 = false)
    (place : ∀ j x, paley (arm j) x → x ∈ E → Placed W f first t M xs ls j x) :
    ∃ a, (∀ b, b ∉ W.openArms → a b = f b) ∧ QMap W.links a ∧
      (OpenWord.front (W.palette a) W.path univ ∩ W.palette a W.last).Nonempty := by
  obtain ⟨flag,live⟩ := scan_covered (start_covered t m) ls legal
  rw [lastType] at live
  obtain ⟨j,x,front,near,allowed⟩ := close_mark (shared_size live) e
  exact apply_placement path front (place j x (incident_true.1 (bit_neighbourhood.1 (mem_view.1 near))) allowed)

/-- One run spanning the full path. The finite states construct two
compatible arm colours before the incidence facts of the word are used. -/
theorem run_transfer [OneOpen.Tables scalarRows] {W : OpenWord} {f : ℕ → CleanWindow.Colour} {first : ℕ} {t : Bool}
    {M E : PathWord.Colours} {r : CleanWindow.Colour} {xs : List (ℕ × Bool)} {ls : List Letter}
    (path : W.path = (first,t) :: xs) (m : M.card = 5) (e : E.card = 5) (legal : Legal false ls)
    (rq : paley r 0) (place : ∀ j x b, paley (arm j) b → paley b r → paley x b → x ∈ E →
      Placed W f first t M xs ls j x) :
    ∃ a, (∀ b, b ∉ W.openArms → a b = f b) ∧ QMap W.links a ∧
      (OpenWord.front (W.palette a) W.path univ ∩ W.palette a W.last).Nonempty := by
  obtain ⟨flag,live⟩ := scan_covered (start_covered t m) ls legal
  obtain ⟨j,x,front,can,allowed⟩ := close_mark (run_size live rq) e
  obtain ⟨b,ab,br,xb⟩ := bit_closing.1 (mem_view.1 can)
  exact apply_placement path front (place j x b ab br xb allowed)

end Seven.OneOpen
