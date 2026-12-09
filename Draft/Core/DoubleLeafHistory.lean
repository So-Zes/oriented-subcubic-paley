module

public import Draft.Core.CloseRetainedRun

@[expose] public section

/-! # Six physical colours after closing both runs at their ordered inner sites -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel
local notation "R" => reduction T ctx d clean hK oH dH same
local notation "bond" => RouteIndex.bond G v

theorem double_leaf_history [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] (ok : (R).Admissible ps) {j h k : ℕ} (pos : 0 < j) (jh : j < h)
    (hk : h < k) (bound : k ≤ sel.extent) {m n : LegMove} (distinct : m≠n)
    (one : m ∈ C.openRuns) (two : n ∈ C.openRuns)
    (F : RunView G C.conditions V C.openVariables (v 0) (v j) m)
    (J : RunView G C.conditions V C.openVariables (v 0) (v h) n)
    (regular : ∀ i, 0 < i → i < k → i≠j → i≠h → OrdinaryAt (T:=T) C i)
    (marked : h+1<k → ∀ z, Interior G V (v (k-1)) z → z ∈ C.arms)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) (f : ℕ → Colour) (req : QMap C.conditions f) :
    ∃ B : Colours, 6≤B.card ∧ (C.word (zone sel) ctx.oriented xs last).PrefixDraw f
      (m.arms∪n.arms) (chainLinks m∪chainLinks n) k B := by
  let W := C.word (zone sel) ctx.oriented xs last
  obtain ⟨Y,zero,fwd⟩ := ColourChange.start_normalization (f J.left) J.sense
  have dis : Disjoint n.arms m.arms := disjoint_left.2 (fun {z} zn zm =>
    distinct (T.family.private_arms m (mem_filter.1 one).1 n (mem_filter.1 two).1 z zm zn))
  have into {e : LegMove} (live : e ∈ C.openRuns) : e.arms ⊆ C.openVariables :=
    fun _ hz => C.unconverted T (mem_filter.1 live).1 (mem_filter.1 live).2.1 (mem_filter.1 live).2.2 hz
  have active := into two J.members.1
  have diff : J.first ∉ m.arms := fun bad => disjoint_left.1 dis J.members.1 bad
  have straight : Y.sign (dir G J.first (v 0))=true := (congrArg Y.sign (J.frame.left.eq_dir ctx.oriented).symm).trans fwd
  obtain ⟨U,live,turn,draw⟩ := keep_leaf_arm T ctx d clean hK oH dH same C ok pos (by omega) one F active diff J.frame.left.nb
    (fun i lo hi => regular i lo (by omega) (by omega) (by omega)) order Y f req straight
  have state : OneOpen.Covered (Y.sign (bond (j+1-1))) false U := by simpa only [Nat.add_sub_cancel,turn] using live
  obtain ⟨V',p,reached,read⟩ := indexed_gap T ctx d clean hK oH dH same C ok order Y f req
    (i:=j+1) (j:=h) (by omega) (by omega) (by omega) (into one) state draw
    (fun i hl hu => regular i (by omega) (by omega) (by omega) (by omega))
  obtain ⟨B,six,atH⟩ := close_retained_run ctx C (by omega) (by omega) two J order Y f req zero fwd (into one) dis reached read
  have all : m.arms∪n.arms ⊆ C.openVariables := union_subset (into one) (into two)
  obtain ⟨D,width,ready⟩ := gap_six T ctx d clean hK oH dH same C ok order Y f req (i:=h+1) (j:=k)
    (by omega) (by omega) bound all six atH (fun i lower upper => regular i (by omega) upper (by omega) (by omega)) marked
  exact OpenWord.local_six width ready

end Seven.LegCut
