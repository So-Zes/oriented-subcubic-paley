module

public import Draft.Core.ForkReadings
public import Draft.Core.ForkReindex
public import Draft.Core.ReverseLegPins
public import Draft.Core.ForkSingleSide
public import Draft.Core.ForkBands
public import Draft.Core.ReverseWordData

@[expose] public section

/-! # Raw bounded witnesses on both sides of the physical branch -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

structure ForkScan [OneOpen.Tables scalarRows] (G : ArcPin.ArcSet) (O : Finset ℕ) (L : (ℕ → Colour) → ℕ → Colours)
    (path : List (ℕ × Bool)) (root : ℕ) (phase : Bool) (M : Finset LegMove) (f : ℕ → Colour) : Prop where
  closed : (∀ z ∈ O, Nb G z root → z ∈ earlyArms M) → ∃ B : Colours, 6≤B.card ∧
    ∀ x ∈ B, ∀ base : ℕ → Colour, (∀ z, z ∉ O → base z=f z) → HalfDraw L path M base x
  indexed : ∀ a ∈ O, Nb G a root → a ∉ earlyArms M →
    (∀ z ∈ O, Nb G z root → z=a ∨ z ∈ earlyArms M) → ∀ Y : ColourChange, Y.sign (dir G a root)=true →
    ∃ U, OneOpen.Covered (Y.sign phase) false U ∧ ∀ j x, Y.labels x ∈ U j → ∀ base : ℕ → Colour,
      (∀ z, z ∉ O → base z=f z) → Y.labels (base a)=OneOpen.arm j → HalfDraw L path M base x

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)

theorem physical_half [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] (ok : (reduction T ctx d clean hK oH dH same).Admissible ps)
    {n D b : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    (range : sel.range=.fork D b) {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) (f : ℕ → Colour)
    (req : QMap C.conditions f) :
    let W := C.word (zone sel) ctx.oriented xs last
    ForkScan G C.openVariables W.palette (segment W.path 0 b) (atIndex sel 0) (RouteIndex.bond G (atIndex sel) (b-1))
      (leftRuns (T:=T) C b) f := by
  constructor
  · intro full
    exact closed_fork_half T ctx d clean hK oH dH same C ok failure S ends range full order f req
  · intro a active edge out all Y straight
    obtain ⟨U,state,draw⟩ := open_fork_half T ctx d clean hK oH dH same C ok failure S ends range active edge out all
      order Y f req straight
    exact ⟨U,state,fun _ _ hx base outside atA => OpenWord.indexed_raw draw hx base outside atA⟩

variable (complete : (legs.runIndex girth).FullRuns)
local notation "P" => fullSelection legs girth complete
local notation "U" => backwardsSelection (legs:=legs) (girth:=girth) complete
local notation "v" => atIndex P

include legs girth complete in
theorem physical_halves [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] (T : MoveCatalog G K
    (sites (legs:=legs) (girth:=girth) (fullSelection legs girth complete))
    (arms (legs:=legs) (girth:=girth) (fullSelection legs girth complete))) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
    (ok : (reduction T ctx d clean hK oH dH same).Admissible ps) {n D b : ℕ}
    (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (range : (P).range=.fork D b)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes P) (f : ℕ → Colour) (req : QMap C.conditions f) :
    let W := C.word (zone P) ctx.oriented xs last
    let t := RouteIndex.bond G v (b-1)
    ForkScan G C.openVariables W.palette (segment W.path 0 b) (v 0) t (leftRuns (T:=T) C b) f ∧
      ForkScan G C.openVariables W.palette (OpenWord.backward last (segment W.path b W.path.length))
        (v (P).extent) t (rightRuns (T:=T) C b) f := by
  let W := C.word (zone P) ctx.oriented xs last
  refine ⟨physical_half T ctx d clean hK oH dH same C ok failure S ends range order f req,?_⟩
  have extent := fork_extent range
  obtain ⟨_,positive,hi,_⟩ := fork_indices range
  obtain ⟨T',C',moves,graph,conditions,runs,opens,_,words⟩ := T.reindexed C (backwards_sites complete) (backwards_arms complete)
    (zone P) (zone U) ctx.oriented
  have ok' := backwards_admissible complete range T T' moves graph ctx d clean hK oH dH same ok
  let W' := C'.word (zone U) ctx.oriented (w::mid.reverse) u
  have scan := physical_half T' ctx d clean hK _ _ _ C' ok' failure S ends (backwards_range complete range)
    (xs:=w::mid.reverse) (last:=u) rfl f (conditions.symm ▸ req)
  have matchWords := (words xs (w::mid.reverse) last u).1
  have palettes : W'.palette=W.palette := by funext g z; simp only [OpenWord.palette,show W'.contacts=W.contacts from matchWords]
  have path : W'.path=OpenWord.backward last W.path := (backwards_path complete ctx order).symm
  have length : W.path.length=(P).extent := by
    change (signedPath G last xs).length=_
    have sizes := congrArg List.length order
    rw [List.length_append,List.length_singleton,nodes_length] at sizes
    rw [signed_length]
    omega
  have lastRoot : atIndex U 0=v (P).extent := by simpa only [Nat.sub_zero] using backwards_site complete (i:=0) (Nat.zero_le _)
  have rightRunsEq := backwards_left complete T T' C C' runs (b:=b) (by omega)
  have phase := backwards_bond complete ctx positive (by omega : b<(P).extent)
  change ForkScan G C'.openVariables W'.palette (segment W'.path 0 (D-b)) (atIndex U 0)
    (RouteIndex.bond G (atIndex U) (D-b-1)) (leftRuns (T:=T') C' (D-b)) f at scan
  have traversal : segment W'.path 0 ((P).extent-b)=OpenWord.backward last (segment W.path b W.path.length) := by
    rw [path,←length,OpenWord.backward_segment]
  rw [←extent,opens,palettes,traversal,lastRoot,rightRunsEq,phase] at scan
  exact scan

end Seven.LegCut
