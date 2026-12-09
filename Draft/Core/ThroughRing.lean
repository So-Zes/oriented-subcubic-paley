module

public import Draft.Core.PortTemplate
public import Draft.Core.PentagonThrough

@[expose] public section

/-!
# The five boundary vertices of an isolated pentagon

All five have distinct names. They form an independent set, and the
external neighbours of two consecutive rim sites have no common
neighbour. The last assertion is needed when replacing the pentagon
by a small tree.
-/

namespace Seven.Through

def pentagon : PortTemplate 5 5 where
  inner := [(0,1),(1,2),(2,3),(3,4),(4,0)]
  spot := id
  left i := i-1
  right i := i+1

private theorem valid : pentagon.Valid := by
  constructor
  · constructor <;> decide +kernel
  · decide +kernel

theorem from_path {G : Finset (ℕ × ℕ)} {x a b c y : ℕ} (p : PentPath G x a b c y) (xy : Nb G x y) :
    ∃ v : Fin 5 → ℕ, TemplateCopy pentagon.edges G v ∧ v 0 = x ∧ v 1 = a ∧ v 2 = b ∧ v 3 = c ∧ v 4 = y := by
  let v : Fin 5 → ℕ := [x,a,b,c,y].get
  refine ⟨v,⟨List.nodup_iff_injective_get.1 p.1,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro e he
  have es := List.mem_toFinset.1 he
  change e ∈ [(0,1),(1,2),(2,3),(3,4),(4,0)] at es
  simp only [List.mem_cons,List.not_mem_nil,or_false] at es
  rcases es with rfl | rfl | rfl | rfl | rfl
  · exact p.2.1
  · exact p.2.2.1
  · exact p.2.2.2.1
  · exact p.2.2.2.2
  · exact xy.symm

variable {G : Finset (ℕ × ℕ)} {v p : Fin 5 → ℕ}

structure Rim (G : Finset (ℕ × ℕ)) (v p : Fin 5 → ℕ) : Prop where
  copy : TemplateCopy pentagon.edges G v
  chart : pentagon.Chart G v p

theorem rim_exists (graph : C4C G) (girth : Girth5 G) (copy : TemplateCopy pentagon.edges G v) :
    ∃ p, Rim G v p := by
  obtain ⟨p,q⟩ := PortTemplate.exists_chart valid graph girth copy
  exact ⟨p,copy,q⟩

namespace Rim

variable (h : Rim G v p)
include h

theorem step (i : Fin 5) : Nb G (v i) (v (i+1)) :=
  h.copy.nb ((by decide +kernel : ∀ j : Fin 5, Nb pentagon.edges j (j+1)) i)

theorem port (i : Fin 5) : Nb G (v i) (p i) := h.chart.contact i

theorem different (girth : Girth5 G) : Function.Injective p := by
  intro i j eq
  by_contra ij
  apply h.chart.separated h.copy girth ij _ eq
  exact (by decide +kernel : ∀ i j : Fin 5, i ≠ j → Nb pentagon.edges i j ∨
    ∃ a, Nb pentagon.edges i a ∧ Nb pentagon.edges a j) i j ij

theorem path (i : Fin 5) : PentPath G (v i) (v (i+1)) (v (i+2)) (v (i+3)) (v (i+4)) := by
  have cert := (by decide +kernel : ∀ i : Fin 5, [i,i+1,i+2,i+3,i+4].Nodup ∧
    Nb pentagon.edges (i+1) (i+2) ∧ Nb pentagon.edges (i+2) (i+3) ∧ Nb pentagon.edges (i+3) (i+4)) i
  exact ⟨cert.1.map h.copy.1,h.step i,h.copy.nb cert.2.1,h.copy.nb cert.2.2.1,h.copy.nb cert.2.2.2⟩

theorem previous (i : Fin 5) : Nb G (v i) (v (i+4)) :=
  h.copy.nb ((by decide +kernel : ∀ j : Fin 5, Nb pentagon.edges j (j+4)) i)

theorem independent (girth : Girth5 G) (sep : NoSharedPentagon G) (i j : Fin 5) :
    ¬ Nb G (p i) (p j) := by
  have one (a : Fin 5) := (girth.consecutive_ports (h.step a) (h.port a) (h.port (a+1))
    (h.chart.patch.outer a (a+1)).symm (h.chart.patch.outer (a+1) a).symm).2
  have outside (i j : Fin 5) : p j ∉ [v i,v (i+1),v (i+2),v (i+3),v (i+4)] := by
    simp [h.chart.patch.outer]
  have two (a : Fin 5) := (sep.distance_two_ports girth (h.path a) (h.previous a)
    (h.port a) (h.port (a+2)) (outside a a) (outside a (a+2))).2
  rcases (by decide +kernel : ∀ i j : Fin 5, i = j ∨ j = i+1 ∨ i = j+1 ∨ j = i+2 ∨ i = j+2) i j with
    rfl | rfl | rfl | rfl | rfl
  · exact fun e => girth.nb_ne e rfl
  · exact one i
  · exact fun e => one j e.symm
  · exact two i
  · exact fun e => two j e.symm

theorem no_common (girth : Girth5 G) (sep : NoSharedPentagon G) (i : Fin 5) (w : ℕ) :
    Nb G (p i) w → ¬ Nb G (p (i+1)) w := by
  intro first second
  exact sep.no_common_port girth ((h.path i).next (h.previous i)) (h.step i) (h.port i) (h.port (i+1))
    (h.chart.patch.outer _ _) (h.chart.patch.outer _ _).symm (h.chart.patch.outer _ _).symm first second

theorem spoke_only (girth : Girth5 G) {i j : Fin 5} (edge : Nb G (v i) (p j)) : i = j := by
  rcases h.chart.patch.nb i (p j) edge with ⟨a,eq,_⟩ | ⟨a,eq,member⟩
  · exact (h.chart.patch.outer a j eq).elim
  · obtain ⟨k,_,pair⟩ := List.mem_map.1 member
    obtain ⟨ki,ka⟩ := Prod.mk.inj pair
    exact ki.symm.trans (ka.trans ((h.different girth eq).symm))

end Rim
end Seven.Through
