module

public import Draft.Core.ChainPinCounts
public import Draft.Core.GateCases

@[expose] public section

/-! # Which chain clusters can need a gate

The low-cardinality cases of G1 contain no paired chain. A tight fork
case can have two end pieces joined directly, with a possible necklace
closing arc. Every longer chain exceeds the number of forbidden pins.
-/

namespace Seven.LegCut

open Finset InducedClusters SquareChain

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
  (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
  (same : SameSupport T.family.graph)
local notation "R" => reduction T ctx d clean hK oH dH same

theorem counted_in_cluster (i : Index T.family.graph) {S : ArcPin.ArcSet} (sub : S ⊆ cluster i) :
    (T.family.effectiveOn (head sel) (cluster i) S).card ≤ ((R).effective i).card ∧
      (T.family.runOn S).card ≤ ((R).onCluster i ∩ (R).runs).card := by
  classical
  let L := slots T ctx
  have eff : (T.family.effectiveOn (head sel) (cluster i) S).image L.pin ⊆ (R).effective i := by
    intro p hp
    obtain ⟨m,hm,rfl⟩ := mem_image.1 hp
    obtain ⟨mem,key,good⟩ := mem_filter.1 hm
    exact (R).mem_effective.2 ⟨(R).mem_onCluster.2 ⟨mem_image_of_mem _ mem,(m.pin_old _).symm ▸ sub key⟩,good⟩
  have run : (T.family.runOn S).image L.pin ⊆ (R).onCluster i ∩ (R).runs := by
    intro p hp
    obtain ⟨m,hm,rfl⟩ := mem_image.1 hp
    obtain ⟨mem,key,paired⟩ := mem_filter.1 hm
    exact mem_inter.2 ⟨(R).mem_onCluster.2 ⟨mem_image_of_mem _ mem,(m.pin_old _).symm ▸ sub key⟩,
      mem_image_of_mem _ (show m ∈ ChargeSlots.runs T.family from mem_filter.2 ⟨mem,paired⟩)⟩
  have one := card_le_card eff
  have two := card_le_card run
  have ip (A : Finset LegMove) (h : A ⊆ T.family.moves) :
      (A.image L.pin).card=A.card := card_image_of_injOn ((T.family.pin_inj (head sel)).mono h)
  rw [ip (T.family.effectiveOn (head sel) (cluster i) S) (filter_subset ..)] at one
  rw [ip (T.family.runOn S) (filter_subset ..)] at two
  exact ⟨one,two⟩

/-- For G1 even the two-cap chain is excluded. -/
theorem paired_gate {n : ℕ} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem) (pivot : BetaPivot)
    (sep : NoSharedPentagon G) (i : Index T.family.graph) {S : ArcPin.ArcSet} (pair : Paired S)
    (sub : S ⊆ cluster i) (hits : ∀ A ⊆ cluster i, Obstruction A → S ⊆ A) :
    let e := ((R).effective i).card
    let t := ((R).onCluster i ∩ (R).runs).card
    4≤e ∧ (t≤1 → 5≤e) ∧ ((R).runCount=0 → 6≤e) ∧
      (¬ShortPair S → 5≤e ∧ (t≤1 → 6≤e) ∧ ((R).runCount=0 → 7≤e)) := by
  have test := pin_test T ctx d clean hK oH dH same h s pivot i sub hits
  obtain ⟨four,five,six,long⟩ := pair.pin_count sub (subset i) ctx.oriented (dH.mono (subset i)) oH girth sep (head sel) test
  obtain ⟨e,r⟩ := counted_in_cluster T ctx d clean hK oH dH same i sub
  have plain (noRun : (R).runCount=0) : T.family.plain S := by
    intro m hm _
    by_contra diff
    have live : m ∈ ChargeSlots.runs T.family := mem_filter.2 ⟨hm,diff⟩
    have pos := card_pos.2 (show (ChargeSlots.runs T.family).Nonempty from ⟨m,live⟩)
    change (ChargeSlots.runs T.family).card=0 at noRun
    omega
  exact ⟨four.trans e,fun few => (five (r.trans few)).trans e,fun no => (six (plain no)).trans e,
    fun notShort => ⟨(long notShort).1.trans e,fun few => ((long notShort).2.1 (r.trans few)).trans e,
      fun no => ((long notShort).2.2 (plain no)).trans e⟩⟩

def SmallChain (S : ArcPin.ArcSet) := ∃ l, PairTable.Shape l ∧ PairTable.Copy l S

/-- The only additional models in the last three gate cases are two directly joined caps. -/
theorem violated_shapes {n : ℕ} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (noMap : Stmt.ObstructionNoMap) (attach : ObstructionAttachment) (tips : ObstructionTipSquare)
    (pivot : BetaPivot) (sep : NoSharedPentagon G) (i : Index T.family.graph) (v : (R).Violation i) :
    (∃ B : BicliqueFrame (cluster i), B.sites = InducedClusters.sites i) ∨
      ∃ S ⊆ cluster i, Obstruction S ∧ (∀ A ⊆ cluster i, Obstruction A → A=S) ∧ (cluster i=S ∨ ∃ e, e ∉ S ∧ cluster i=insert e S) ∧
        (SmallChain S ∨ (ShortPair S ∧ ∃ D b, (R).range=.fork D b ∧ (R).runCount≤2)) := by
  rcases shape same noMap attach tips oH dH i with ⟨S,bad,sub,unique,closed⟩ | ⟨B,sites,_⟩
  · refine Or.inr ⟨S,sub,bad,unique,closed.imp_right (fun ⟨e,off,inc,_⟩ => ⟨e,off,inc⟩),?_⟩
    rcases obstruction_parts bad with small | pair
    · exact Or.inl small
    · have info := paired_gate T ctx d clean hK oH dH same h s pivot sep i pair sub
          (fun A sA bad' => (unique A sA bad').ge)
      have allRuns : ((R).onCluster i ∩ (R).runs).card ≤ (R).runCount :=
        (card_le_card inter_subset_right).trans (R).runs_le
      rcases v with ⟨few,small⟩ | ⟨_,small⟩ | ⟨D,b,kind,no,cover⟩ | ⟨D,b,kind,count,five,cover⟩ | ⟨D,b,kind,count,four,_,cover⟩
      · exact False.elim (by have := info.2.1 few; omega)
      · exact False.elim (by have := info.1; omega)
      · refine Or.inr ⟨?_,D,b,kind,by omega⟩
        by_contra long
        have lower := (info.2.2.2 long).2.2 no
        have budget := (R).budget
        rw [kind] at budget
        change (R).forbidden.card+(R).runCount≤6 at budget
        have cap := card_le_card cover
        omega
      · refine Or.inr ⟨?_,D,b,kind,by omega⟩
        by_contra long
        have lower := (info.2.2.2 long).2.1 (by omega)
        rw [cover,five] at lower
        omega
      · refine Or.inr ⟨?_,D,b,kind,by omega⟩
        by_contra long
        have lower := (info.2.2.2 long).1
        rw [cover,four] at lower
        omega
  · exact Or.inl ⟨B,sites⟩

end Seven.LegCut
