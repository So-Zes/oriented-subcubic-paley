module

public import Draft.Core.WindowArms
public import Draft.Core.WindowCheck

@[expose] public section

/-!
# Permitted choices at each exterior origin

A single origin permits a five-colour set. A double origin permits three
new colours at the origin itself. Distances in the cycle determine exactly
which two coincidences can alter the boundary colours of the window.
-/

namespace Seven.CleanWindow

variable {k : ℕ} {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {q : CycleChart G K true k}

theorem CycleChart.boundary (q : CycleChart G K true k) (girth : Girth5 G) :
    (∀ j, q.o 0 = q.arm j → j = 2) ∧ (∀ j, q.o 4 = q.arm j → j = 0) := by
  have nums : (0 : Site k)+1=1 ∧ (1 : Site k)+1=2 ∧ (2 : Site k)+1=3 ∧
      (3 : Site k)+1=4 ∧ (0 : Site k) ≠ 2 ∧ (2 : Site k) ≠ 4 := by
    simp (disch := omega) [Fin.ext_iff,Fin.val_add,Nat.mod_eq_of_lt]
  obtain ⟨z,o,t,h,n02,n24⟩ := nums
  have n01 := (z ▸ q.consecutive girth 0).1
  have n34 := (h ▸ q.consecutive girth 3).1
  have n02 := q.two_away girth n02 (z ▸ (q.along 0).nb) (o ▸ (q.along 1).nb)
  have n24 := q.two_away girth n24 (t ▸ (q.along 2).nb) (h ▸ (q.along 3).nb)
  constructor
  · intro j eq
    fin_cases j <;> dsimp [CycleChart.arm,middle] at eq ⊢ <;> grind
  · intro j eq
    fin_cases j <;> dsimp [CycleChart.arm,middle] at eq ⊢ <;> grind

namespace WindowArms

structure Menus (w : WindowArms q) (f : ℕ → Colour) where
  atArm : Fin 3 → Origin
  flexible : ∀ j, w.right (q.arm j) ∈ K → (atArm j).flexible = true
  single : ∀ j, w.right (q.arm j) ∉ K → ∀ t ∈ (atArm j).options, ∀ c, bit t.1 c = true →
    ∃ a, paley (f (w.left (q.arm j))) a ∧ paley a (f (w.right (q.arm j))) ∧ paley a c
  double : ∀ j, w.right (q.arm j) ∈ K → ∀ t ∈ (atArm j).options,
    paley (f (w.left (q.arm j))) t.2 ∧ t.1 = row t.2

theorem exists_menus (w : WindowArms q) {f : ℕ → Colour} (hf : QMap w.family.graph f) :
    Nonempty (Menus w f) := by
  classical
  have localMenu (j : Fin 3) : ∃ o : Origin,
      (w.right (q.arm j) ∈ K → o.flexible = true) ∧
      (w.right (q.arm j) ∉ K → ∀ t ∈ o.options, ∀ c, bit t.1 c = true →
        ∃ a, paley (f (w.left (q.arm j))) a ∧ paley a (f (w.right (q.arm j))) ∧ paley a c) ∧
      (w.right (q.arm j) ∈ K → ∀ t ∈ o.options, paley (f (w.left (q.arm j))) t.2 ∧ t.1 = row t.2) := by
    by_cases h : w.right (q.arm j) ∈ K
    · exact ⟨.double _,fun _ => rfl,fun no => (no h).elim,fun _ _ ht => double_option ht⟩
    · have arc : paley (f (w.right (q.arm j))) (f (w.left (q.arm j))) :=
        hf (w.family.edge (q.arm j)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (w.single_at.2 h)))
      obtain ⟨i,code⟩ := mark_code _ (PathWord.mark_card true arc)
      refine ⟨.marked i,fun old => (h old).elim,?_,fun old => (h old).elim⟩
      intro _ t ht c hc
      rw [marked_option ht] at hc
      have mem := code ▸ mem_view.2 hc
      exact PathWord.mem_mark.1 mem
  choose m spec using localMenu
  exact ⟨⟨m,fun j => (spec j).1,fun j => (spec j).2.1,fun j => (spec j).2.2⟩⟩

/-- A selected origin before the individual marked vertices have been restored. -/
noncomputable def replace (q : CycleChart G K true k) (f : ℕ → Colour) (u : Fin 3 → Colour) (a : ℕ) : Colour :=
  if h : ∃ j, q.arm j = a then u h.choose else f a

theorem replace_arm (w : WindowArms q) (f : ℕ → Colour) (u : Fin 3 → Colour) (j : Fin 3) :
    replace q f u (q.arm j) = u j := by
  have h : ∃ i, q.arm i = q.arm j := ⟨j,rfl⟩
  rw [replace,dite_eq_left h,w.inj h.choose_spec]

theorem replace_other (f : ℕ → Colour) (u : Fin 3 → Colour) {a} (h : ∀ j, q.arm j ≠ a) :
    replace q f u a = f a := by
  rw [replace,dite_eq_right (by simpa using h)]

theorem endpoints (w : WindowArms q) (girth : Girth5 G) (f : ℕ → Colour) (u : Fin 3 → Colour) :
    replace q f u (q.o 0) = (if q.o 0 = q.arm 2 then u 2 else f (q.o 0)) ∧
    replace q f u (q.o 4) = (if q.o 4 = q.arm 0 then u 0 else f (q.o 4)) := by
  have ends := q.boundary girth
  constructor
  · split_ifs with he
    · rw [he,w.replace_arm]
    · apply replace_other
      intro j eq
      exact he ((ends.1 j eq.symm) ▸ eq.symm)
  · split_ifs with he
    · rw [he,w.replace_arm]
    · apply replace_other
      intro j eq
      exact he ((ends.2 j eq.symm) ▸ eq.symm)

end WindowArms
end Seven.CleanWindow
