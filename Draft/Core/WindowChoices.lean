module

public import Draft.Core.WindowMenus
public import Draft.Core.WindowTable
public import Draft.Core.WindowRing

@[expose] public section

/-!
# Reading the window certificate on an actual cycle

The first and last origins of the window can coincide with one middle
origin each. Translate the exterior colouring at the last one and then
substitute the colours selected by the table at precisely these flags.
-/

namespace Seven.CleanWindow

variable {k : ℕ} {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {q : CycleChart G K true k}

private theorem mid_val (j : Fin 3) : (middle k j).val = j.val+1 := by
  fin_cases j <;> simp (disch := omega) [middle,Nat.mod_eq_of_lt]

private theorem middle_palette (out : Site k → Colour) (t : Fin 3 → Mask × Colour) (j : Fin 3) :
    palette out (t 0).1 (t 1).1 (t 2).1 (middle k j) = (t j).1 := by
  unfold palette
  rw [mid_val]
  fin_cases j <;> rfl

private theorem outer_palette (out : Site k → Colour) (t : Fin 3 → Mask × Colour) (i : Site k)
    (off : ∀ j, i ≠ middle k j) : palette out (t 0).1 (t 1).1 (t 2).1 i = row (out i) := by
  have dif (j : Fin 3) : i.val ≠ j.val + 1 := fun h => off j (Fin.ext (h.trans (mid_val j).symm))
  have a : i.val ≠ 1 := dif 0
  have b : i.val ≠ 2 := dif 1
  have c : i.val ≠ 3 := dif 2
  unfold palette
  split <;> first | rfl | contradiction

namespace WindowArms

variable {w : WindowArms q} {f : ℕ → Colour}

structure Choice (w : WindowArms q) (f : ℕ → Colour) (menu : Menus w f) where
  opt : Fin 3 → Mask × Colour
  allowed : ∀ j, opt j ∈ (menu.atArm j).options
  c : Site k → Colour
  along : ∀ i, paley (c i) (c (i+1))
  middle_ok : ∀ j, bit (opt j).1 (c (middle k j)) = true
  outside_ok : ∀ i, (∀ j, i ≠ middle k j) → paley (replace q f (fun j => (opt j).2) (q.o i)) (c i)

theorem exists_choice (w : WindowArms q) (m : Menus w f) (girth : Girth5 G) (zero : f (q.o 4) = 0) :
    Nonempty (Choice w f m) := by
  let left := decide (q.o 0 = q.arm 2)
  let right := decide (q.o 4 = q.arm 0)
  have hl (h : left = true) : (m.atArm 2).flexible = true := by
    have eq : q.o 0 = q.arm 2 := of_decide_eq_true h
    have ne : (0 : Site k) ≠ middle k 2 := by
      intro same
      have h := congrArg Fin.val same
      rw [mid_val] at h
      change 0 = 3 at h
      omega
    exact m.flexible 2 ((w.another_contact eq ne).symm ▸ q.member 0)
  have hr (h : right = true) : (m.atArm 0).flexible = true := by
    have eq : q.o 4 = q.arm 0 := of_decide_eq_true h
    have ne : (4 : Site k) ≠ middle k 0 := by
      intro same
      have h := congrArg Fin.val same
      rw [mid_val] at h
      simp (disch := omega) [Nat.mod_eq_of_lt] at h
    exact m.flexible 0 ((w.another_contact eq ne).symm ▸ q.member 4)
  obtain ⟨a,ha,b,hb,d,hd,z,hz,win⟩ := ready (m.atArm 0) (m.atArm 1) (m.atArm 2) (f (q.o 0)) hl hr
  let t : Fin 3 → Mask × Colour := ![a,b,d]
  let out (i : Site k) := replace q f (fun j => (t j).2) (q.o i)
  have ends := w.endpoints girth f (fun j => (t j).2)
  have first : out 0 = (if left then d.2 else f (q.o 0)) := by
    simpa [out,left,t] using ends.1
  have last : out 4 = (if right then a.2 else 0) := by
    simpa [out,right,t,zero] using ends.2
  obtain ⟨c,along,col⟩ := colour_ring out (t 0).1 (t 1).1 (t 2).1 z (last.symm ▸ hz) (first.symm ▸ win)
  refine ⟨⟨t,?_,c,along,?_,?_⟩⟩
  · intro j
    fin_cases j
    · exact ha
    · exact hb
    · exact hd
  · intro j
    simpa only [middle_palette] using col (middle k j)
  · intro i hi
    exact bit_row.1 ((outer_palette out t i hi) ▸ col i)

end WindowArms
end Seven.CleanWindow
