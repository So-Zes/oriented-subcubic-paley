module

public import Draft.Core.BoundedCensus
public import Draft.Core.BoundedPrimary
public import Draft.Core.GrowthMenuTable
public import Draft.Core.SquareMatching
public import Draft.Core.GrownStrategies
public import Draft.Core.GrownWordTable
public import Draft.Core.BetaCoverage
public import Draft.Core.BetaPatch
public import Draft.Core.PivotNames
public import Draft.Parts.Obst.Beta
public import Draft.Parts.Obst.NoMap

@[expose] public section

/-!
# Excluding a square in an exact-order failure

A reversed request enlarges the four-cycle by two vertices, while a
punctured beta is restored at its actual ports. The word and bounded
palettes close the remaining cases of the physical square classification.
The arc-library cut bound and directed obstruction pivot then give girth five.
-/

namespace Seven
open Bounded SquareMasks

theorem SquareChart.finite_maps {n G c s o} (m : SquareChart G c s o) (h : CoreFailure n G)
    (finite : FiniteFourPole (del G (squareVertices c))) : Maps G := by
  let frame := m.frame h
  obtain ⟨menu,p,small,values⟩ := finite_menu frame h.graph finite
  have size : (squareVertices c).card=4 := by simp [squareVertices]
  have order := h.order
  have ten := h.ten
  have support := h.graph.support_four_pole m.subset (by omega) (by omega) frame.four
  have total := Finset.card_sdiff_add_card_eq_card m.subset
  have large : menu.data.2=false := by
    cases e : menu.data.2
    · rfl
    · have four := small e
      rw [support] at four
      omega
  obtain ⟨j,mem,a,fit⟩ := menu.primary large p o
  obtain ⟨f,map,eq⟩ := values j mem
  exact m.maps_fit h.graph.oriented map (eq ▸ fit)

theorem GrownSquare.finite_maps {n G c s t o i j x y} (m : GrownSquare G c s t o i j x y)
    (h : CoreFailure n G) (asked : (i,j) ∈ SquareGrow.requests (strategy o))
    (finite : FiniteFourPole (del G (SquareGrow.shore c s i j))) : Maps G := by
  obtain ⟨menu,p,_,values⟩ := finite_menu (m.frame h) h.graph finite
  obtain ⟨a,mem,fit⟩ := menu.enlarged p o i j x y asked
  obtain ⟨f,map,eq⟩ := values a mem
  exact m.maps h.graph.oriented map (eq ▸ fit)

theorem GrownSquare.resolve {n G c s t o i j x y} (m : GrownSquare G c s t o i j x y)
    (h : CoreFailure n G) (small : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap)
    (bound : ObstructionAttachment) (pivot : BetaPivot) (asked : (i,j) ∈ SquareGrow.requests (strategy o)) :
    Maps G := by
  let frame := m.frame h
  obtain ⟨choice,legal,noArcs,extension⟩ := SquareGrow.secondary o i j x y asked
  rcases frame.no_arc_cases h small sound bound pivot choice legal noArcs with
    ⟨f,map,good⟩ | ⟨_,π,chain⟩ | finite
  · exact m.maps h.graph.oriented map (extension _ good)
  · exact GrownWord.maps m h.graph.oriented asked π chain
  · exact m.finite_maps h asked finite

theorem SquareChart.reverse_maps {n G c s o} (m : SquareChart G c s o) (h : CoreFailure n G)
    (small : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap) (bound : ObstructionAttachment)
    (pivot : BetaPivot) {i j : Fin 4} (asked : (i,j) ∈ SquareGrow.requests (strategy o))
    (rev : (s j,s i) ∈ G) : Maps G := by
  have ten := h.ten
  have ord := h.order
  obtain ⟨t,x,y,grown⟩ := m.enlarge h.graph (by omega) i j rev
  exact grown.resolve h small sound bound pivot asked

theorem SquareChart.beta_maps {G c s o} (m : SquareChart G c s o) (h : C4C G)
    {i j : Fin 4} (asked : (i,j) ∈ SquareGrow.requests (strategy o))
    (beta : PairTable.BetaRim G (squareVertices c) (s i,s j)) : Maps G := by
  obtain ⟨e,eo,ei,ej,facts⟩ := BetaChart.coverage o i j asked
  subst o
  subst i
  subst j
  obtain ⟨view⟩ := BetaChart.exists_view beta
  exact BetaChart.View.maps e facts view m h

theorem SquareChart.two_arcs {n G c t o} (sq : SquareChart G c t o) (h : CoreFailure n G)
    (small : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap) (bound : ObstructionAttachment)
    (pivot : BetaPivot) {i j k l : Fin 4} (row : strategy o = .twoArcs i j k l) : Maps G := by
  rcases sq.two_arc_cases h small sound bound row with map | ⟨_,_,asked,back⟩ | ⟨_,_,asked,beta⟩ | finite
  · exact map
  · exact sq.reverse_maps h small sound bound pivot asked back
  · exact sq.beta_maps h.graph asked beta
  · exact sq.finite_maps h finite

set_option maxRecDepth 16000 in
theorem CoreFailure.square_elimination {n G} (h : CoreFailure n G) (small : Stmt.ObstructionTheorem)
    (sound : Stmt.ObstructionNoMap) (bound : ObstructionAttachment) (pivot : BetaPivot) : Girth5 G := by
  apply h.girth_of_square_maps
  intro c t o sq
  rcases sq.outcomes h small sound bound pivot with map | ⟨_,π,word⟩ | ⟨_,_,asked,back⟩ |
    ⟨_,_,asked,beta⟩ | finite
  · exact map
  · exact sq.word_maps h π word
  · exact sq.reverse_maps h small sound bound pivot asked back
  · exact sq.beta_maps h.graph asked beta
  · exact sq.finite_maps h finite

theorem CoreFailure.girth_of_directed_pivot {n G} (failure : CoreFailure n G)
    (small : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap)
    (pivot : DirectedObstructionPivot) : Girth5 G :=
  failure.square_elimination small sound obstructionCut pivot.named

/-- A least failure has girth at least five under the small-graph obstruction theorem. -/
theorem CoreFailure.girth_of_obstruction_theorem {n G} (failure : CoreFailure n G)
    (small : Stmt.ObstructionTheorem) : Girth5 G := by
  apply failure.girth_of_directed_pivot small obstructionNoMap
  intro _ _ bad oriented present thin
  exact Obst.obs_pivot bad oriented present thin

end Seven
