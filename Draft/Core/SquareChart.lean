module

public import Draft.Core.SquareTable
public import Draft.Core.SquarePorts
public import Draft.Core.FourPoleRequests

@[expose] public section

/-!
# Transferring the 256 square strategies to a concrete cubic graph

A square names each corner and each exterior neighbour. Its eight
directions give the table index. Any exterior colouring realizing the
chosen strategy extends to the original graph.
-/

set_option maxRecDepth 16000

namespace Seven
open SquareMasks

structure SquareChart (G : Finset (ℕ × ℕ)) (c s : Fin 4 ↪ ℕ) (o : Fin 256) : Prop where
  outside : ∀ i, s i ∉ squareVertices c
  stars : ∀ i w, Nb G (c i) w ↔ w = c (i-1) ∨ w = c (i+1) ∨ w = s i
  cycle : ∀ i : Fin 4, o.val.testBit i.val = dir G (c i) (c (i+1))
  spokes : ∀ i : Fin 4, o.val.testBit (4+i.val) = dir G (c i) (s i)

namespace SquareChart

variable {G : Finset (ℕ × ℕ)} {c s : Fin 4 ↪ ℕ} {o : Fin 256}

def rim : List (Fin 4 × Fin 4) := [(0,1),(1,2),(2,3),(3,0)]

def pins : List (Fin 4 × Fin 4) := [(0,0),(1,1),(2,2),(3,3)]

private theorem on_square (x : Fin 4 ↪ ℕ) (i : Fin 4) : x i ∈ squareVertices x :=
  Finset.mem_map.2 ⟨i,Finset.mem_univ _,rfl⟩

theorem edge (m : SquareChart G c s o) (i : Fin 4) : Nb G (c i) (c (i+1)) :=
  (m.stars i _).2 (Or.inr (Or.inl rfl))

theorem outer (m : SquareChart G c s o) (i : Fin 4) : OuterAt G (squareVertices c) (s i) :=
  ⟨m.outside i, c i, on_square c i, ((m.stars i _).2 (Or.inr (Or.inr rfl))).symm⟩

theorem subset (m : SquareChart G c s o) : squareVertices c ⊆ supp G := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.1 hv
  exact (m.edge i).left_mem

theorem patch (m : SquareChart G c s o) : Patch G c s rim pins := by
  refine ⟨c.injective, fun i j eq => m.outside j (eq ▸ on_square c i), ?_⟩
  intro i w edge
  rcases (m.stars i w).1 edge with h | h | h
  · refine Or.inl ⟨i-1, h, Or.inr ?_⟩
    have all : ∀ i : Fin 4, (i-1,i) ∈ rim := by decide +kernel
    exact all i
  · refine Or.inl ⟨i+1, h, Or.inl ?_⟩
    have all : ∀ i : Fin 4, (i,i+1) ∈ rim := by decide +kernel
    exact all i
  · refine Or.inr ⟨i, h, ?_⟩
    have all : ∀ i : Fin 4, (i,i) ∈ pins := by decide +kernel
    exact all i

theorem maps_fit (m : SquareChart G c s o) (ori : Oriented G) {f : ℕ → Fin 7}
    (hf : QMap (del G (squareVertices c)) f) {a : Labels} (fit : Fits o.val a (f ∘ s)) : Maps G := by
  have rangeEq : range c = squareVertices c := by simp [range,squareVertices,Finset.map_eq_image]
  apply m.patch.maps_dir ori hf (by rw [rangeEq]) a
  · intro e he
    have succ : ∀ e ∈ rim, e.2 = e.1+1 := by decide +kernel
    rw [succ e he, ← m.cycle]
    exact fit.1 e.1
  · intro e he
    have fixed : ∀ e ∈ pins, e.2 = e.1 := by decide +kernel
    rw [fixed e he, ← m.spokes]
    exact fit.2 e.1

theorem maps (m : SquareChart G c s o) (ori : Oriented G) {f : ℕ → Fin 7}
    (hf : QMap (del G (squareVertices c)) f) (good : (strategy o).Realizes (f ∘ s)) : Maps G := by
  obtain ⟨a,fit⟩ := strategy_extends o good
  exact m.maps_fit ori hf fit

theorem full_or_unequal (m : SquareChart G c s o) (h : C4C G)
    (simple : strategy o = .full ∨ ∃ i j, strategy o = .unequal i j) : Maps G := by
  have size : (squareVertices c).card = 4 := by simp [squareVertices]
  rcases simple with trivial | ⟨i,j,ineq⟩
  · obtain ⟨f,hf⟩ := h.maps_del' m.subset (Finset.card_pos.1 (by omega))
    exact m.maps h.oriented hf (trivial ▸ True.intro)
  · have ne : i ≠ j := by simpa [ineq,Strategy.Legal] using strategy_legal o
    obtain ⟨f,hf,diff⟩ := h.one_inequality m.subset (by omega) (m.outer i) (m.outer j) (s.injective.ne ne)
    exact m.maps h.oriented hf (ineq ▸ diff)

end SquareChart

theorem C4C.square_chart {G : Finset (ℕ × ℕ)} (h : C4C G) (order : 8 ≤ (supp G).card)
    (c : Fin 4 ↪ ℕ) (rim : ∀ i : Fin 4, Nb G (c i) (c (i+1))) :
    ∃ (s : Fin 4 ↪ ℕ) (o : Fin 256), SquareChart G c s o := by
  obtain ⟨s, hstar⟩ := h.square_ports order c rim
  obtain ⟨o,cycle,spokes⟩ := SquareMasks.encode (fun i => dir G (c i) (c (i+1)))
    (fun i => dir G (c i) (s i))
  exact ⟨s,o,fun i => (hstar i).1,fun i => (hstar i).2,cycle,spokes⟩

/-- The remaining square cases may be solved by realizing their strategy or
by using its exceptional four-pole. -/
theorem CoreFailure.girth_of_square_maps {n G} (h : CoreFailure n G)
    (closed : ∀ (c s : Fin 4 ↪ ℕ) (o : Fin 256), SquareChart G c s o → Maps G) : Girth5 G := by
  have order := h.order
  have ten := h.ten
  refine ⟨h.graph.no_triangle (by omega), ?_⟩
  intro a b d t ad bt ab bd dt ta
  have ab' := h.graph.oriented.ne_of_nb ab
  have bd' := h.graph.oriented.ne_of_nb bd
  have dt' := h.graph.oriented.ne_of_nb dt
  have at' := (h.graph.oriented.ne_of_nb ta).symm
  let c : Fin 4 ↪ ℕ := ⟨![a,b,d,t],by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have rim : ∀ i : Fin 4, Nb G (c i) (c (i+1)) := by
    intro i
    fin_cases i
    · exact ab
    · exact bd
    · exact dt
    · exact ta
  obtain ⟨s,o,m⟩ := h.graph.square_chart (by omega) c rim
  exact h.bad (closed c s o m)

end Seven
