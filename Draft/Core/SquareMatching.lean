module

public import Draft.Core.FourFramePorts
public import Draft.Core.GrownCheck
public import Draft.Core.FiniteFourPole

@[expose] public section

/-!
# The graph outcomes for square strategies

A pair of disjoint directed requests either extends the square, meets a
reversed arc, identifies an induced punctured beta, or leaves a bounded
four-pole after the two fresh arcs are removed. The last alternative uses
cyclic four-connectivity at the original four ports.
-/

namespace Seven
open SquareMasks

/-- A legal strategy without requested arcs reduces to a colouring, an exterior
square word, or a bounded cubic completion. It applies to either square shore. -/
theorem FourFrame.no_arc_cases {n G X t} (frame : FourFrame G X t) (h : CoreFailure n G)
    (small : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap) (bound : ObstructionAttachment)
    (pivot : BetaPivot) (choice : Strategy) (legal : choice.Legal) (none : SquareGrow.requests choice=[]) :
    (∃ f, QMap (del G X) f ∧ choice.Realizes (f ∘ t)) ∨
      FourFrame.HasWord (del G X) t ∨ FiniteFourPole (del G X) := by
  cases choice with
  | full =>
    obtain ⟨f,map⟩ := h.graph.maps_del' frame.subset (Finset.card_pos.1 (by have := frame.large; omega))
    exact Or.inl ⟨f,map,True.intro⟩
  | unequal i j =>
    obtain ⟨f,map,different⟩ := h.graph.one_inequality frame.subset (by have := frame.large; omega)
      (frame.outer i) (frame.outer j) (t.injective.ne legal)
    exact Or.inl ⟨f,map,different⟩
  | twoUnequal i j k l =>
    exact (frame.two_inequalities h small sound pivot legal).imp_right Or.inl
  | tree i j k l o => exact frame.tree_case h small sound bound pivot legal o
  | arc i j => simp [SquareGrow.requests] at none
  | twoArcs i j k l => simp [SquareGrow.requests] at none

private theorem index_data : ∀ i j k l : Fin 4, [i,j,k,l].Nodup →
    i≠j ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ k≠l ∧ ∀ a, a=i ∨ a=j ∨ a=k ∨ a=l := by decide +kernel

set_option maxRecDepth 16000 in
theorem SquareChart.two_arc_cases {n G c t o} (sq : SquareChart G c t o) (h : CoreFailure n G)
    (small : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap) (bound : ObstructionAttachment)
    {i j k l : Fin 4} (row : strategy o = .twoArcs i j k l) :
    Maps G ∨
      (∃ p q, (p,q) ∈ SquareGrow.requests (strategy o) ∧ (t q,t p) ∈ G) ∨
      (∃ p q, (p,q) ∈ SquareGrow.requests (strategy o) ∧ PairTable.BetaRim G (squareVertices c) (t p,t q)) ∨
      FiniteFourPole (del G (squareVertices c)) := by
  let X := squareVertices c
  let A := del G X
  let e := (t i,t j)
  let f := (t k,t l)
  let D : Finset (ℕ × ℕ) := {e,f}
  let J := A ∪ D
  let frame := sq.frame h
  have large := frame.large
  have distinct : [i,j,k,l].Nodup := by simpa [row,Strategy.Legal] using strategy_legal o
  obtain ⟨ij,ik,il,jk,jl,kl,all⟩ := index_data i j k l distinct
  have asked₁ : (i,j) ∈ SquareGrow.requests (strategy o) := by simp [row,SquareGrow.requests]
  have asked₂ : (k,l) ∈ SquareGrow.requests (strategy o) := by simp [row,SquareGrow.requests]
  have paint {g : ℕ → Fin 7} (map : QMap A g) (p : paley (g (t i)) (g (t j)))
      (q : paley (g (t k)) (g (t l))) : Maps G := sq.maps h.graph.oriented map (row ▸ And.intro p q)
  by_cases back : (t j,t i) ∈ G
  · exact Or.inr (Or.inl ⟨i,j,asked₁,back⟩)
  by_cases back' : (t l,t k) ∈ G
  · exact Or.inr (Or.inl ⟨k,l,asked₂,back'⟩)
  by_cases present : e ∈ A
  · rcases h.fourPole_one_arc small sound frame.subset (by omega) (sq.outer k) (sq.outer l)
        (t.injective.ne kl) with ⟨g,map,second⟩ | rev | beta
    · exact Or.inl (paint map (map.arc present) second)
    · exact (back' rev).elim
    · exact Or.inr (Or.inr (Or.inl ⟨k,l,asked₂,beta⟩))
  by_cases present' : f ∈ A
  · rcases h.fourPole_one_arc small sound frame.subset (by omega) (sq.outer i) (sq.outer j)
        (t.injective.ne ij) with ⟨g,map,first⟩ | rev | beta
    · exact Or.inl (paint map first (map.arc present'))
    · exact (back rev).elim
    · exact Or.inr (Or.inr (Or.inl ⟨i,j,asked₁,beta⟩))
  have apart : PairTable.Apart e f := ⟨t.injective.ne ik,t.injective.ne il,t.injective.ne jk,t.injective.ne jl⟩
  have dis : Disjoint (portPair e) (portPair f) := by
    simp [portPair,e,f,t.injective.eq_iff,Ne.symm ik,Ne.symm il,Ne.symm jk,Ne.symm jl]
  have casesD {d : ℕ × ℕ} (hd : d ∈ D) : d=e ∨ d=f := by simpa [D] using hd
  have sep : SeparatePorts D := by
    intro a ha b hb ne
    rcases casesD ha with rfl | rfl <;> rcases casesD hb with rfl | rfl
    · exact (ne rfl).elim
    · exact dis
    · exact dis.symm
    · exact (ne rfl).elim
  have noLoops : ∀ d ∈ D, d.1 ≠ d.2 := by
    intro d hd
    rcases casesD hd with rfl | rfl
    · exact t.injective.ne ij
    · exact t.injective.ne kl
  have outer : ∀ d ∈ D, ∀ z ∈ portPair d, OuterAt G X z := by
    intro d hd z mem
    rcases casesD hd with rfl | rfl <;> simp only [portPair,Finset.mem_insert,Finset.mem_singleton] at mem <;>
      rcases mem with rfl | rfl <;> exact sq.outer _
  have opp : ∀ d ∈ D,(d.2,d.1)∉G := by
    intro d hd
    exact (casesD hd).elim (fun eq => eq ▸ back) (fun eq => eq ▸ back')
  have ed : e∈D := Finset.mem_insert_self ..
  have fd : f∈D := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ports : supp D = outerPorts G X := by
    refine Finset.Subset.antisymm (fun v hv => ?_) ?_
    · obtain ⟨p,hp,s⟩ := mem_supp_ports.1 hv
      exact mem_outerPorts.2 (outer p hp v s)
    · rw [← frame.ports h.graph]
      intro v hv
      obtain ⟨a,rfl⟩ := mem_range.1 hv
      rcases all a with rfl | rfl | rfl | rfl
      · exact fst_mem_supp ed
      · exact snd_mem_supp ed
      · exact fst_mem_supp fd
      · exact snd_mem_supp fd
  have fresh : Disjoint A D := by
    refine Finset.disjoint_left.2 fun a ha hd => ?_
    exact (casesD hd).elim (fun eq => present (eq ▸ ha)) (fun eq => present' (eq ▸ ha))
  rcases h.two_new_arcs small sound bound frame.subset (by omega) frame.room frame.four ports sep noLoops outer opp fresh
      with ⟨g,map⟩ | beta | beta | closed
  · exact Or.inl (paint (map.mono Finset.subset_union_left) (map.arc (Finset.mem_union_right _ ed))
      (map.arc (Finset.mem_union_right _ fd)))
  · exact Or.inr (Or.inr (Or.inl ⟨i,j,asked₁,beta⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨k,l,asked₂,beta⟩))
  · obtain ⟨suppJ,cubic⟩ := h.graph.matching_completion frame.subset (by omega) frame.room frame.four ports sep noLoops fresh
    obtain ⟨ori,_,_⟩ := legal_direct_requests h.graph.oriented h.subcubic sep noLoops outer opp
    have size : X.card=4 := by simp [X,squareVertices]
    have total : (supp G \ X).card + X.card = (supp G).card := Finset.card_sdiff_add_card_eq_card frame.subset
    rw [size,h.order] at total
    have outsideSix : 6 ≤ (supp G \ X).card := by have := h.ten; omega
    have cut : Carved J A := by
      apply Carved.arcs (Finset.mem_union_right _ ed) (Finset.mem_union_right _ fd) apart
      · rw [suppJ]
        exact outsideSix
      · ext d
        simp only [D,Finset.mem_erase,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
        constructor
        · exact fun hd => ⟨fun eq => present' (eq ▸ hd),fun eq => present (eq ▸ hd),Or.inl hd⟩
        · rintro ⟨nf,ne,hA | eq | eq⟩
          · exact hA
          · exact (ne eq).elim
          · exact (nf eq).elim
    exact (closed_puncture h small sound frame.subset (by omega) suppJ.le Finset.Subset.rfl
      closed ori cubic cut).imp_right (fun finite => Or.inr (Or.inr finite))

set_option maxRecDepth 16000 in
/-- The four exceptional geometries of a primary square after its exterior
strategy and all smaller-graph surgeries have been applied. -/
theorem SquareChart.outcomes {n G c t o} (sq : SquareChart G c t o) (h : CoreFailure n G)
    (small : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap)
    (bound : ObstructionAttachment) (pivot : BetaPivot) :
    Maps G ∨ FourFrame.HasWord (del G (squareVertices c)) t ∨
      (∃ p q, (p,q) ∈ SquareGrow.requests (strategy o) ∧ (t q,t p) ∈ G) ∨
      (∃ p q, (p,q) ∈ SquareGrow.requests (strategy o) ∧ PairTable.BetaRim G (squareVertices c) (t p,t q)) ∨
      FiniteFourPole (del G (squareVertices c)) := by
  by_cases noArcs : SquareGrow.requests (strategy o)=[]
  · rcases (sq.frame h).no_arc_cases h small sound bound pivot (strategy o) (strategy_legal o) noArcs with
      ⟨f,map,good⟩ | ⟨_,π,word⟩ | finite
    · exact Or.inl (sq.maps h.graph.oriented map good)
    · exact Or.inr (Or.inl ⟨_,π,word⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr finite)))
  cases row : strategy o with
  | full => simp [row,SquareGrow.requests] at noArcs
  | unequal i j => simp [row,SquareGrow.requests] at noArcs
  | twoUnequal i j k l => simp [row,SquareGrow.requests] at noArcs
  | tree i j k l sign => simp [row,SquareGrow.requests] at noArcs
  | arc i j =>
    have ne : i ≠ j := by simpa [row,Strategy.Legal] using strategy_legal o
    have asked : (i,j) ∈ SquareGrow.requests (.arc i j) := by simp [SquareGrow.requests]
    have size : (squareVertices c).card = 4 := by simp [squareVertices]
    rcases h.fourPole_one_arc small sound sq.subset (by omega) (sq.outer i) (sq.outer j) (t.injective.ne ne) with
      ⟨f,map,edge⟩ | back | beta
    · exact Or.inl (sq.maps h.graph.oriented map (row ▸ edge))
    · exact Or.inr (Or.inr (Or.inl ⟨i,j,asked,back⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,j,asked,beta⟩)))
  | twoArcs i j k l =>
    rcases sq.two_arc_cases h small sound bound row with map | rest
    · exact Or.inl map
    · exact Or.inr (Or.inr (row ▸ rest))

end Seven
