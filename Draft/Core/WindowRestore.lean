module

public import Draft.Core.CycleGlue
public import Draft.Core.WindowChoices

@[expose] public section

/-!
# Restoring the three selected origins

On a marked two-path the colour of the origin depends on its cycle site.
At a double origin the chosen recolouring agrees with the row used for
every other contact of that origin. All neighbours outside the cycle
and outside the selected origins retain their exterior labels.
-/

namespace Seven.CleanWindow.WindowArms

variable {k : ℕ} {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {q : CycleChart G K true k}
variable {w : WindowArms q} {f : ℕ → Colour} {m : Menus w f}

theorem Choice.labels (ch : Choice w f m) :
    ∃ u : Fin 3 → Colour, ∀ j, paley (f (w.left (q.arm j))) (u j) ∧
      (w.right (q.arm j) ∉ K → paley (u j) (f (w.right (q.arm j)))) ∧
      paley (u j) (ch.c (middle k j)) ∧ (w.right (q.arm j) ∈ K → u j = (ch.opt j).2) := by
  classical
  have site (j : Fin 3) : ∃ a, paley (f (w.left (q.arm j))) a ∧
      (w.right (q.arm j) ∉ K → paley a (f (w.right (q.arm j)))) ∧
      paley a (ch.c (middle k j)) ∧ (w.right (q.arm j) ∈ K → a = (ch.opt j).2) := by
    by_cases h : w.right (q.arm j) ∈ K
    · obtain ⟨left,mask⟩ := m.double j h _ (ch.allowed j)
      have ok := ch.middle_ok j
      rw [mask] at ok
      exact ⟨_,left,fun n => (n h).elim,bit_row.1 ok,fun _ => rfl⟩
    · obtain ⟨a,left,right,spoke⟩ := m.single j h _ (ch.allowed j) _ (ch.middle_ok j)
      exact ⟨a,left,fun _ => right,spoke,fun old => (h old).elim⟩
  choose u prop using site
  exact ⟨u,prop⟩

theorem Choice.restore (ch : Choice w f m) (ori : Oriented G) (hf : QMap w.family.graph f) : Maps G := by
  obtain ⟨u,h⟩ := ch.labels
  let F := replace q f u
  have atArm (j : Fin 3) : F (q.arm j) = u j := w.replace_arm f u j
  have atLeft (j : Fin 3) : F (w.left (q.arm j)) = f (w.left (q.arm j)) :=
    replace_other f u (fun i => (w.left_ne j i).symm)
  have atRight (j : Fin 3) : F (w.right (q.arm j)) = f (w.right (q.arm j)) :=
    replace_other f u (fun i => (w.right_ne j i).symm)
  have atEdge (j : Fin 3) (x : ℕ) (b : Bool) (edge : SArc (del G K) b (q.arm j) x) :
      incident b (F (q.arm j)) (F x) := by
    have ⟨e,_,outside⟩ := sarc_del.1 edge
    rw [atArm]
    rcases ((w.star j).nb x).1 e.nb with rfl | rfl | rfl
    · exact False.elim (outside (q.member _))
    · rw [e.unique ori (sarc_false.2 (w.incoming j)),atLeft]
      exact (h j).1
    · rw [e.unique ori (sarc_true.2 (w.outgoing j)),atRight]
      exact (h j).2.1 outside
  have old : QMap (del G w.removed) f := hf.mono Finset.subset_union_left
  have saved {a : ℕ} (outK : a ∉ K) (fresh : ¬ ∃ j, q.arm j = a) : a ∉ w.removed := by
    apply Finset.notMem_union.2
    exact ⟨outK,fun sm => fresh (mem_range.1 (Finset.mem_filter.1 sm).1)⟩
  have exterior : QMap (del G K) F := by
    apply qmap_iff_sarc.2
    intro a b s e
    by_cases ha : ∃ j, q.arm j = a
    · obtain ⟨j,rfl⟩ := ha
      exact atEdge j b s e
    by_cases hb : ∃ j, q.arm j = b
    · obtain ⟨j,rfl⟩ := hb
      exact incident_not.1 (atEdge j a (!s) e.symm)
    obtain ⟨ed,oa,ob⟩ := sarc_del.1 e
    change incident s (replace q f u a) (replace q f u b)
    rw [replace_other f u (fun j e => ha ⟨j,e⟩),replace_other f u (fun j e => hb ⟨j,e⟩)]
    exact old.sarc (sarc_del.2 ⟨ed,saved oa ha,saved ob hb⟩)
  apply q.glue ori exterior ch.c ch.along
  intro i
  by_cases mid : ∃ j, middle k j = i
  · obtain ⟨j,rfl⟩ := mid
    change paley (F (q.arm j)) _
    rw [atArm]
    exact (h j).2.2.1
  have off (j : Fin 3) : i ≠ middle k j := fun eq => mid ⟨j,eq.symm⟩
  have ok := ch.outside_ok i off
  by_cases selected : ∃ j, q.arm j = q.o i
  · obtain ⟨j,eq⟩ := selected
    have right := w.another_contact eq.symm (off j)
    have shared := (h j).2.2.2 (right.symm ▸ q.member i)
    rw [←eq,w.replace_arm] at ok
    rw [←eq,atArm,shared]
    exact ok
  · have fresh := fun j ej => selected ⟨j,ej⟩
    rw [replace_other f _ fresh] at ok
    change paley (replace q f u (q.o i)) _
    rwa [replace_other f u fresh]

end Seven.CleanWindow.WindowArms
