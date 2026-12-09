module

public import Draft.Core.PatchFault

@[expose] public section

/-! Kernel witnesses for every inadmissible chord and repeated port in the two pentagon charts. -/

namespace Seven.PentagonUnion

private def sixChord : Array (Fault 8) := #[
  (.triangle 0 0 0), .triangle 0 0 0, .triangle 0 0 0, (.quadrangle 0 1 4 3),
  (.triangle 0 1 4), .triangle 0 0 0, (.quadrangle 0 1 7 6), (.triangle 0 1 7),
  .triangle 0 0 0, (.triangle 1 1 1), (.triangle 0 1 2), (.quadrangle 0 1 3 2),
  .triangle 0 0 0, (.triangle 0 1 5), (.quadrangle 0 1 6 5), .triangle 0 0 0,
  .triangle 0 0 0, (.triangle 0 1 2), (.triangle 2 2 2), .triangle 0 0 0,
  (.quadrangle 0 1 4 2), (.triangle 0 2 5), (.quadrangle 0 2 6 5), (.quadrangle 0 1 7 2),
  (.quadrangle 0 1 4 3), (.quadrangle 0 1 3 2), .triangle 0 0 0, (.triangle 3 3 3),
  .triangle 0 0 0, (.quadrangle 0 2 3 5), (.theta ![0,3,2,1,4,5,6]), (.quadrangle 1 4 3 7),
  (.triangle 0 1 4), .triangle 0 0 0, (.quadrangle 0 1 4 2), .triangle 0 0 0,
  (.triangle 4 4 4), (.quadrangle 0 1 4 5), (.quadrangle 1 4 6 7), (.triangle 1 4 7),
  .triangle 0 0 0, (.triangle 0 1 5), (.triangle 0 2 5), (.quadrangle 0 2 3 5),
  (.quadrangle 0 1 4 5), (.triangle 5 5 5), .triangle 0 0 0, (.quadrangle 0 1 7 5),
  (.quadrangle 0 1 7 6), (.quadrangle 0 1 6 5), (.quadrangle 0 2 6 5), (.theta ![0,3,2,1,4,5,6]),
  (.quadrangle 1 4 6 7), .triangle 0 0 0, (.triangle 6 6 6), .triangle 0 0 0,
  (.triangle 0 1 7), .triangle 0 0 0, (.quadrangle 0 1 7 2), (.quadrangle 1 4 3 7),
  (.triangle 1 4 7), (.quadrangle 0 1 7 5), .triangle 0 0 0, (.triangle 7 7 7)]
private theorem sixChord_ok : ∀ i j : Fin 8, Nb six.edges i j ∨
    (sixChord[8*i.val+j.val]?.getD (.triangle 0 0 0)).Fits (insert (i,j) six.edges) := by decide +kernel

private def sixPort : Array (Fault 9) := #[
  .triangle 0 0 0, (.triangle 8 2 3), (.quadrangle 8 2 3 4), (.quadrangle 0 2 8 5),
  (.theta ![0,6,5,1,7,2,8]), (.theta ![0,7,1,2,8,5,6]), (.triangle 8 2 3), .triangle 0 0 0,
  (.triangle 8 3 4), (.theta ![0,3,2,1,4,5,8]), .triangle 0 0 0, (.theta ![1,3,4,0,2,7,8]),
  (.quadrangle 8 2 3 4), (.triangle 8 3 4), .triangle 0 0 0, (.theta ![0,4,1,2,3,5,8]),
  (.theta ![1,6,7,0,5,4,8]), (.quadrangle 8 4 1 7), (.quadrangle 0 2 8 5), (.theta ![0,3,2,1,4,5,8]),
  (.theta ![0,4,1,2,3,5,8]), .triangle 0 0 0, (.triangle 8 5 6), (.quadrangle 8 5 6 7),
  (.theta ![0,6,5,1,7,2,8]), .triangle 0 0 0, (.theta ![1,6,7,0,5,4,8]), (.triangle 8 5 6),
  .triangle 0 0 0, (.triangle 8 6 7), (.theta ![0,7,1,2,8,5,6]), (.theta ![1,3,4,0,2,7,8]),
  (.quadrangle 8 4 1 7), (.quadrangle 8 5 6 7), (.triangle 8 6 7), .triangle 0 0 0]
private theorem sixPort_ok : ∀ i j : Fin 6, i = j ∨ (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨ 
    (sixPort[6*i.val+j.val]?.getD (.triangle 0 0 0)).Fits (touch six.edges (six.spot i) (six.spot j)) := by decide +kernel

theorem six_chart {G : Finset (ℕ × ℕ)} {v : Fin 8 → ℕ} (copy : TemplateCopy six.edges G v)
    (g : C4C G) (girth : Girth5 G) (noTheta : NoTheta G) : ∃ p, six.Chart G v p := by
  apply PortTemplate.exists_chart_of_induced (P := six) (by constructor <;> decide +kernel) g copy
  intro i j edge
  exact induced_of_fault copy g girth noTheta (fun i j => (sixChord_ok i j).imp_right (fun h => ⟨_,h⟩)) edge

private def fiveChord : Array (Fault 9) := #[
  (.triangle 0 0 0), .triangle 0 0 0, .triangle 0 0 0, (.quadrangle 0 1 4 3),
  (.triangle 0 1 4), .triangle 0 0 0, (.quadrangle 0 1 7 6), (.triangle 0 1 7),
  (.quadrangle 0 2 3 8), .triangle 0 0 0, (.triangle 1 1 1), (.triangle 0 1 2),
  (.quadrangle 0 1 3 2), .triangle 0 0 0, (.triangle 0 1 5), (.quadrangle 0 1 6 5),
  .triangle 0 0 0, (.quadrangle 1 4 3 8), .triangle 0 0 0, (.triangle 0 1 2),
  (.triangle 2 2 2), .triangle 0 0 0, (.quadrangle 0 1 4 2), (.triangle 0 2 5),
  (.quadrangle 0 2 6 5), (.quadrangle 0 1 7 2), (.triangle 8 2 3), (.quadrangle 0 1 4 3),
  (.quadrangle 0 1 3 2), .triangle 0 0 0, (.triangle 3 3 3), .triangle 0 0 0,
  (.quadrangle 0 2 3 5), (.triangle 8 3 6), (.quadrangle 1 4 3 7), .triangle 0 0 0,
  (.triangle 0 1 4), .triangle 0 0 0, (.quadrangle 0 1 4 2), .triangle 0 0 0,
  (.triangle 4 4 4), (.quadrangle 0 1 4 5), (.quadrangle 1 4 6 7), (.triangle 1 4 7),
  (.triangle 8 3 4), .triangle 0 0 0, (.triangle 0 1 5), (.triangle 0 2 5),
  (.quadrangle 0 2 3 5), (.quadrangle 0 1 4 5), (.triangle 5 5 5), .triangle 0 0 0,
  (.quadrangle 0 1 7 5), (.triangle 8 5 6), (.quadrangle 0 1 7 6), (.quadrangle 0 1 6 5),
  (.quadrangle 0 2 6 5), (.triangle 8 3 6), (.quadrangle 1 4 6 7), .triangle 0 0 0,
  (.triangle 6 6 6), .triangle 0 0 0, .triangle 0 0 0, (.triangle 0 1 7),
  .triangle 0 0 0, (.quadrangle 0 1 7 2), (.quadrangle 1 4 3 7), (.triangle 1 4 7),
  (.quadrangle 0 1 7 5), .triangle 0 0 0, (.triangle 7 7 7), (.triangle 8 6 7),
  (.quadrangle 0 2 3 8), (.quadrangle 1 4 3 8), (.triangle 8 2 3), .triangle 0 0 0,
  (.triangle 8 3 4), (.triangle 8 5 6), .triangle 0 0 0, (.triangle 8 6 7),
  (.triangle 8 8 8)]
private theorem fiveChord_ok : ∀ i j : Fin 9, Nb five.edges i j ∨
    (fiveChord[9*i.val+j.val]?.getD (.triangle 0 0 0)).Fits (insert (i,j) five.edges) := by decide +kernel

private def fivePort : Array (Fault 10) := #[
  .triangle 0 0 0, (.quadrangle 9 2 3 4), (.quadrangle 0 2 9 5), (.theta ![0,7,1,2,9,5,6]),
  (.quadrangle 8 3 2 9), (.quadrangle 9 2 3 4), .triangle 0 0 0, (.theta ![0,4,1,2,3,5,9]),
  (.quadrangle 1 4 9 7), (.quadrangle 8 3 4 9), (.quadrangle 0 2 9 5), (.theta ![0,4,1,2,3,5,9]),
  .triangle 0 0 0, (.quadrangle 9 5 6 7), (.quadrangle 8 6 5 9), (.theta ![0,7,1,2,9,5,6]),
  (.quadrangle 1 4 9 7), (.quadrangle 9 5 6 7), .triangle 0 0 0, (.quadrangle 8 6 7 9),
  (.quadrangle 8 3 2 9), (.quadrangle 8 3 4 9), (.quadrangle 8 6 5 9), (.quadrangle 8 6 7 9),
  .triangle 0 0 0]
private theorem fivePort_ok : ∀ i j : Fin 5, i = j ∨ 
    (fivePort[5*i.val+j.val]?.getD (.triangle 0 0 0)).Fits (touch five.edges (five.spot i) (five.spot j)) := by decide +kernel

theorem five_chart {G : Finset (ℕ × ℕ)} {v : Fin 9 → ℕ} (copy : TemplateCopy five.edges G v)
    (g : C4C G) (girth : Girth5 G) (noTheta : NoTheta G) : ∃ p, five.Chart G v p := by
  apply PortTemplate.exists_chart_of_induced (P := five) (by constructor <;> decide +kernel) g copy
  intro i j edge
  exact induced_of_fault copy g girth noTheta (fun i j => (fiveChord_ok i j).imp_right (fun h => ⟨_,h⟩)) edge

theorem only_midpoints {G : Finset (ℕ × ℕ)} {v : Fin 8 → ℕ} {p : Fin 6 → ℕ} (copy : TemplateCopy six.edges G v)
    (q : six.Chart G v p) (g : C4C G) (girth : Girth5 G) (none : NoTheta G) {i j} (eq : p i = p j) :
    i = j ∨ (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) := by
  rcases sixPort_ok i j with h | h | h | bad
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact (contact_of_fault copy q g girth none bad eq).elim

theorem six_ports {G : Finset (ℕ × ℕ)} {v : Fin 8 → ℕ} {p : Fin 6 → ℕ} (copy : TemplateCopy six.edges G v)
    (q : six.Chart G v p) (g : C4C G) (girth : Girth5 G) (noTheta : NoTheta G) :
    Function.Injective p ∨ p 1 = p 4 := by
  by_cases e : p 1 = p 4
  · exact Or.inr e
  left
  intro i j eq
  rcases sixPort_ok i j with same | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | bad
  · exact same
  · exact (e eq).elim
  · exact (e eq.symm).elim
  · exact (contact_of_fault copy q g girth noTheta bad eq).elim

theorem five_ports {G : Finset (ℕ × ℕ)} {v : Fin 9 → ℕ} {p : Fin 5 → ℕ} (copy : TemplateCopy five.edges G v)
    (q : five.Chart G v p) (g : C4C G) (girth : Girth5 G) (noTheta : NoTheta G) : Function.Injective p := by
  intro i j eq
  rcases fivePort_ok i j with h | bad
  · exact h
  · exact (contact_of_fault copy q g girth noTheta bad eq).elim

theorem enlarge {G : Finset (ℕ × ℕ)} {v : Fin 8 → ℕ} {p : Fin 6 → ℕ} (copy : TemplateCopy six.edges G v)
    (q : six.Chart G v p) (eq : p 1 = p 4) : ∃ w, TemplateCopy five.edges G w := by
  have ext := touch_copy copy (fun i => q.patch.outer i 1) (q.contact 1) (eq.symm ▸ q.contact 4)
  refine ⟨_,ext.1,fun e he => ext.2 e ?_⟩
  have same : five.edges ⊆ touch six.edges (six.spot 1) (six.spot 4) := by decide +kernel
  exact same he

end Seven.PentagonUnion
