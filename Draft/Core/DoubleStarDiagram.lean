module

public import Draft.Core.DoubleStarGirth
public import Draft.Core.Induction
public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# The signed source-sink tree on four given external names

Number the new source and sink zero and one, then the four ports.
The union is a legal subcubic graph provided the four old ports have
one spare incidence apiece. No edge of the new tree joins two old ports.
-/

namespace Seven.Through.DoubleStar

def model : Finset (Fin 6 × Fin 6) := {(0,2),(0,3),(0,1),(4,1),(5,1)}
def graft (v : Fin 6 → ℕ) := ren v model
def ends (v : Fin 6 → ℕ) : Fin 4 → ℕ := v ∘ Fin.natAdd 2

private theorem allSites : ∀ i : Fin 6, i ∈ supp model := by decide +kernel
private theorem degrees : ∀ i : Fin 6, deg model i = if i.val < 2 then 3 else 1 := by decide +kernel
private theorem interior : ∀ i j : Fin 6, Nb model i j → i = 0 ∨ i = 1 ∨ j = 0 ∨ j = 1 := by decide +kernel

theorem hits {v : Fin 6 → ℕ} {a b : ℕ} (arc : Nb (graft v) a b) :
    a = v 0 ∨ a = v 1 ∨ b = v 0 ∨ b = v 1 := by
  obtain ⟨i,j,edge,rfl,rfl⟩ := nb_ren.1 arc
  rcases interior i j edge with rfl | rfl | rfl | rfl <;> simp

theorem legal {B : Finset (ℕ × ℕ)} {v : Fin 6 → ℕ} (inj : Function.Injective v)
    (o : Oriented B) (d : Subcubic B) (left : v 0 ∉ supp B) (right : v 1 ∉ supp B)
    (space : ∀ i, deg B (ends v i) ≤ 2) : Oriented (B ∪ graft v) ∧ Subcubic (B ∪ graft v) := by
  constructor
  · refine oriented_union.2 ⟨o,(by unfold Oriented; decide +kernel : Oriented model).ren inj.injOn,?_⟩
    intro a b base added
    rcases hits (Or.inl added) with eq | eq | eq | eq
    · exact left (eq ▸ snd_mem_supp base)
    · exact right (eq ▸ snd_mem_supp base)
    · exact left (eq ▸ fst_mem_supp base)
    · exact right (eq ▸ fst_mem_supp base)
  · intro x
    have total := deg_union_le B (graft v) x
    by_cases used : x ∈ supp (graft v)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 (supp_ren (g := v) (A := model) ▸ used)
      have count : deg (graft v) (v i) = if i.val < 2 then 3 else 1 := (deg_ren inj.injOn (allSites i)).trans (degrees i)
      rw [count] at total
      rcases (by decide +kernel : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ ∃ j : Fin 4, i = Fin.natAdd 2 j) i with rfl | rfl | ⟨j,rfl⟩
      · rw [deg_eq_zero.2 left] at total
        exact total
      · rw [deg_eq_zero.2 right] at total
        exact total
      · have cap := space j
        change deg B (v (Fin.natAdd 2 j)) ≤ 2 at cap
        have late : ¬ (Fin.natAdd 2 j).val < 2 := by
          change ¬ 2+j.val < 2
          omega
        rw [ite_eq_right late] at total
        omega
    · rw [deg_eq_zero.2 used,Nat.add_zero] at total
      exact total.trans (d x)

theorem girth {B : Finset (ℕ × ℕ)} {v : Fin 6 → ℕ} (inj : Function.Injective v)
    (g : Girth5 B) (left : v 0 ∉ supp B) (right : v 1 ∉ supp B)
    (independent : ∀ i j, ¬ Nb B (ends v i) (ends v j))
    (first : ∀ m, Nb B (ends v 0) m → ¬ Nb B (ends v 1) m)
    (last : ∀ m, Nb B (ends v 2) m → ¬ Nb B (ends v 3) m) : Girth5 (B ∪ graft v) := by
  have fresh₀ : ∀ i : Fin 4, Fin.natAdd 2 i ≠ (0 : Fin 6) := by decide +kernel
  have fresh₁ : ∀ i : Fin 4, Fin.natAdd 2 i ≠ (1 : Fin 6) := by decide +kernel
  apply double_star_girth (x := v 0) (y := v 1) (p := ends v) g (inj.ne (by decide))
    (fun i => inj.ne (fresh₀ i)) (fun i => inj.ne (fresh₁ i)) (inj.comp (Fin.natAdd_injective 4 2))
    independent first last
  · intro a b ax ay bx by' edge
    rcases nb_union.1 edge with old | added
    · exact old
    · exact (hits added).elim (fun eq => (ax eq).elim) (fun rest => rest.elim (fun eq => (ay eq).elim)
        (fun endp => endp.elim (fun eq => (bx eq).elim) (fun eq => (by' eq).elim)))
  · intro w e
    rcases nb_union.1 e with original | tree
    · exact (left original.left_mem).elim
    obtain ⟨i,j,actual,equal,rfl⟩ := nb_ren.1 tree
    obtain rfl := inj equal
    rcases (by decide +kernel : ∀ i : Fin 6, Nb model 0 i → i = 2 ∨ i = 3 ∨ i = 1) j actual with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro w e
    rcases nb_union.1 e with original | tree
    · exact (right original.left_mem).elim
    obtain ⟨i,j,actual,equal,rfl⟩ := nb_ren.1 tree
    obtain rfl := inj equal
    rcases (by decide +kernel : ∀ i : Fin 6, Nb model 1 i → i = 4 ∨ i = 5 ∨ i = 0) j actual with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

end Seven.Through.DoubleStar
