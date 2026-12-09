module

public import Draft.Core.WindowGeometry
public import Draft.Core.SmoothFamily

@[expose] public section

/-!
# Marking the single-contact origins of a clean window

All spokes enter the cycle. Consequently the predecessor of each of the
three chosen origins lies outside the cycle. Its successor lies inside
exactly when the origin has another contact.
-/

namespace Seven.CleanWindow

variable {k : ℕ} {G : Finset (ℕ × ℕ)} {K : Finset ℕ}

def middle (k : ℕ) : Fin 3 → Site k := ![1,2,3]

def CycleChart.arm (q : CycleChart G K true k) (j : Fin 3) := q.o (middle k j)

theorem CycleChart.origin_of_contact (q : CycleChart G K true k) (i : Site k) {a : ℕ}
    (outside : a ∉ K) (adj : Nb G (q.v i) a) : a = q.o i := by
  rcases ((q.star i).nb a).1 adj with eq | eq | eq
  · exact False.elim (outside (eq ▸ q.member _))
  · exact False.elim (outside (eq ▸ q.member _))
  · exact eq

private theorem mid_cases (q : CycleChart G K true k) (girth : Girth5 G)
    (sep : ¬ Nb G (q.o 1) (q.o 3)) :
    Function.Injective q.arm ∧ ∀ i j, ¬ Nb G (q.arm i) (q.arm j) := by
  have eqs : (1 : Site k)+1=2 ∧ (2 : Site k)+1=3 ∧ (1 : Site k) ≠ 3 := by
    simp (disch := omega) [Fin.ext_iff,Fin.val_add,Nat.mod_eq_of_lt]
  obtain ⟨one,two,neq⟩ := eqs
  have ab := one ▸ q.consecutive girth 1
  have bc := two ▸ q.consecutive girth 2
  have ac := q.two_away girth neq (one ▸ (q.along 1).nb) (two ▸ (q.along 2).nb)
  have loop (a : ℕ) : ¬ Nb G a a := fun h => girth.nb_ne h rfl
  constructor
  · intro i j e
    fin_cases i <;> fin_cases j <;> dsimp [CycleChart.arm,middle] at e ⊢ <;> grind
  · intro i j
    fin_cases i <;> fin_cases j <;> dsimp [CycleChart.arm,middle] <;>
      first | exact loop _ | exact ab.2 | exact bc.2 | exact sep |
        exact fun e => ab.2 e.symm | exact fun e => bc.2 e.symm | exact fun e => sep e.symm

structure WindowArms (q : CycleChart G K true k) where
  left : ℕ → ℕ
  right : ℕ → ℕ
  inj : Function.Injective q.arm
  star : ∀ j, Star G (q.arm j) (q.v (middle k j)) (left (q.arm j)) (right (q.arm j))
  incoming : ∀ j, (left (q.arm j),q.arm j) ∈ G
  outgoing : ∀ j, (q.arm j,right (q.arm j)) ∈ G
  left_out : ∀ j, left (q.arm j) ∉ K
  left_ne : ∀ i j, left (q.arm i) ≠ q.arm j
  right_ne : ∀ i j, right (q.arm i) ≠ q.arm j

theorem exists_arms (q : CycleChart G K true k) (graph : C4C G) (girth : Girth5 G)
    (sep : ¬ Nb G (q.o 1) (q.o 3)) : Nonempty (WindowArms q) := by
  classical
  obtain ⟨inj,apart⟩ := mid_cases q girth sep
  have data (j : Fin 3) : ∃ l r, Star G (q.arm j) (q.v (middle k j)) l r ∧
      (l,q.arm j) ∈ G ∧ (q.arm j,r) ∈ G := by
    have e := (q.star (middle k j)).nb₃
    obtain ⟨b,c,st⟩ := exists_star₁ graph.oriented (graph.cubic _ e.right_mem) e.symm
    obtain ⟨s,hb,hc⟩ := (st.not_blocks_iff graph.oriented).1 (q.smooth (middle k j))
    cases s
    · exact ⟨b,c,st,hb,hc⟩
    · exact ⟨c,b,st.swap,hc,hb⟩
  choose l r st inc away using data
  let idx := Function.invFun q.arm
  have atArm (j : Fin 3) : idx (q.arm j) = j := Function.leftInverse_invFun inj j
  refine ⟨⟨l ∘ idx,r ∘ idx,inj,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j
    simpa only [Function.comp_apply,atArm] using st j
  · intro j
    simpa only [Function.comp_apply,atArm] using inc j
  · intro j
    simpa only [Function.comp_apply,atArm] using away j
  · intro j old
    rw [Function.comp_apply,atArm] at old
    obtain ⟨i,eq⟩ := (q.listed _).1 old
    have adj : Nb G (q.v i) (q.arm j) := eq ▸ Or.inl (inc j)
    have same : q.arm j = q.o i := q.origin_of_contact i (q.outside (middle k j)) adj
    have opposite : (q.arm j,l j) ∈ G := by rw [same,←eq]; exact q.spoke i
    exact graph.oriented _ _ (inc j) opposite
  · intro i j eq
    rw [Function.comp_apply,atArm] at eq
    exact apart i j (eq ▸ (st i).nb₂)
  · intro i j eq
    rw [Function.comp_apply,atArm] at eq
    exact apart i j (eq ▸ (st i).nb₃)

namespace WindowArms

variable {q : CycleChart G K true k} (w : WindowArms q)

def singles := (range q.arm).filter fun a => w.right a ∉ K
def removed := K ∪ w.singles

theorem single_at {j : Fin 3} : q.arm j ∈ w.singles ↔ w.right (q.arm j) ∉ K := by
  simp only [singles,Finset.mem_filter,mem_range,and_iff_right (show ∃ i, q.arm i = q.arm j from ⟨j,rfl⟩)]

theorem small : w.singles.card ≤ 3 := by
  calc
    _ ≤ (range q.arm).card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
    _ = 3 := by simp

theorem left_kept (j : Fin 3) : w.left (q.arm j) ∉ w.removed := by
  apply Finset.notMem_union.2
  refine ⟨w.left_out j,fun ha => ?_⟩
  obtain ⟨i,eq⟩ := mem_range.1 (Finset.mem_filter.1 ha).1
  exact w.left_ne j i eq.symm

theorem right_kept (j : Fin 3) (single : w.right (q.arm j) ∉ K) : w.right (q.arm j) ∉ w.removed := by
  apply Finset.notMem_union.2
  refine ⟨single,fun ha => ?_⟩
  obtain ⟨i,eq⟩ := mem_range.1 (Finset.mem_filter.1 ha).1
  exact w.right_ne j i eq.symm

def family : SmoothFamily G w.removed where
  arms := w.singles
  left := w.left
  right := w.right
  removed := Finset.subset_union_right
  left_out a ha := by
    obtain ⟨i,rfl⟩ := mem_range.1 (Finset.mem_filter.1 ha).1
    exact w.left_kept i
  right_out a ha := by
    obtain ⟨i,rfl⟩ := mem_range.1 (Finset.mem_filter.1 ha).1
    exact w.right_kept i (w.single_at.1 ha)
  incoming a ha := by
    obtain ⟨i,rfl⟩ := mem_range.1 (Finset.mem_filter.1 ha).1
    exact w.incoming i
  outgoing a ha := by
    obtain ⟨i,rfl⟩ := mem_range.1 (Finset.mem_filter.1 ha).1
    exact w.outgoing i

theorem subset : w.removed ⊆ supp G := by
  apply Finset.union_subset
  · intro a ha
    obtain ⟨i,rfl⟩ := (q.listed a).1 ha
    exact (q.star i).mem_supp
  · intro a ha
    obtain ⟨i,rfl⟩ := mem_range.1 (Finset.mem_filter.1 ha).1
    exact (w.star i).mem_supp

theorem another_contact {i : Site k} {j : Fin 3} (same : q.o i = q.arm j) (ne : i ≠ middle k j) :
    w.right (q.arm j) = q.v i := by
  have nb : Nb G (q.arm j) (q.v i) := same ▸ (q.star i).nb₃.symm
  rcases ((w.star j).nb _).1 nb with eq | eq | eq
  · exact False.elim (ne (q.inj eq))
  · exact False.elim (w.left_out j (eq ▸ q.member i))
  · exact eq.symm

end WindowArms
end Seven.CleanWindow
