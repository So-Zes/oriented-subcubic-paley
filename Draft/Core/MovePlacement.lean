module

public import Draft.Core.SelectedPositions

@[expose] public section

/-!
# Which arm of a run becomes its physical pin

Choose the higher index of a run starting at zero. For every other run
choose its lower index. This keeps the interior arm for a leaf run and
the site k for the distinguished truncated run.
-/

namespace Seven.LegCut

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {branch : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid branch} {girth : Girth5 G}
local notation "N" => u :: (mid ++ [w])
local notation "P" => legs.runIndex girth

noncomputable def head (sel : (P).Selection) (m : LegMove) : Bool :=
  let x := pos sel m.firstSite
  let y := pos sel m.lastSite
  if min x y=0 then decide (y≤x) else decide (x≤y)

noncomputable def place (sel : (P).Selection) (m : LegMove) := pos sel (m.keptSite (head sel m))
noncomputable def spare (sel : (P).Selection) (m : LegMove) := pos sel (m.otherSite (head sel m))

theorem places (sel : (P).Selection) (m : LegMove) :
    let a := pos sel m.firstSite
    let b := pos sel m.lastSite
    place sel m = (if min a b=0 then max a b else min a b) ∧
      spare sel m = (if min a b=0 then min a b else max a b) := by
  dsimp only
  unfold place spare head LegMove.keptSite LegMove.otherSite
  split_ifs <;> simp_all <;> omega

def SingleShape (r : PinRange) (a : ℕ) : Prop := match r with
  | .truncation k _ => a<k
  | _ => True

def RunShape (r : PinRange) (lo hi : ℕ) : Prop := match r with
  | .fullPath d => lo=0 ∧ hi=d
  | .fork d b => (lo=0 ∧ hi<b) ∨ (b<lo ∧ hi=d) ∨ (lo=0 ∧ hi=d)
  | .truncation k l => (lo=k ∧ hi=l) ∨ (lo=0 ∧ hi<k)

/-- Every ordinary pin in a truncation is strictly before k. -/
theorem single_shape {sel : (P).Selection} (C : MoveCatalog G K (sites sel) (arms sel)) (o : Oriented G)
    {m : LegMove} (hm : m ∈ C.family.moves) (sing : m.first=m.last) : SingleShape sel.range (place sel m) := by
  obtain ⟨base,eq⟩ := ordinary_base C o hm sing
  have placed : place sel m = pos sel m.firstSite := by
    rw [(places sel m).1,←eq]
    simp
  rw [placed]
  have hz := ((mem_sites sel _).1 (C.names m hm).2.1).1
  have hL : (N).idxOf m.firstSite ≤ (P).length := by
    have h := List.idxOf_lt_length_of_mem hz
    change _ ≤ mid.length+1
    simpa [Nat.lt_succ_iff] using h
  cases sel with
  | full spec => cases b : (P).branch <;> simp [RunIndex.Selection.range,b,SingleShape]
  | left anchor spec => exact base
  | right anchor spec =>
    have h := (P).bound anchor spec.member
    change (P).hi anchor < (N).idxOf m.firstSite at base
    change (P).length-(N).idxOf m.firstSite < (P).length-(P).hi anchor
    omega

/-- The numeric run profile of every selected physical key. -/
theorem run_shape {sel : (P).Selection} (C : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K)
    (d : Subcubic G) (clean : NoGoodRun G K) {m : LegMove} (hm : m ∈ C.family.moves) (run : m.first≠m.last) :
    RunShape sel.range (min (pos sel m.firstSite) (pos sel m.lastSite))
      (max (pos sel m.firstSite) (pos sel m.lastSite)) := by
  let e := (m.first,m.last)
  obtain ⟨⟨mem,selected⟩,low,high⟩ := pair_indices C ctx d clean hm run
  have many := (P).bound e mem
  cases sel with
  | full spec =>
    cases choice : (P).branch with
    | none =>
      obtain ⟨x,y⟩ := spec.1 choice e mem
      simpa only [RunIndex.Selection.range,choice,RunShape,pos,RunIndex.Selection.rank,←low,←high] using And.intro x y
    | some b =>
      simpa only [RunIndex.Selection.range,choice,RunShape,pos,RunIndex.Selection.rank,←low,←high] using spec.2 b choice e mem
  | left anchor spec =>
    change e=anchor ∨ (P).hi e<(P).lo anchor at selected
    change RunShape (.truncation ((P).lo anchor) ((P).hi anchor)) _ _
    rcases selected with eq | inside
    · exact Or.inl ⟨low.symm.trans (congrArg (P).lo eq),high.symm.trans (congrArg (P).hi eq)⟩
    · exact Or.inr ⟨low.symm.trans (spec.before_start e mem inside),high.symm ▸ inside⟩
  | right anchor spec =>
    let a := (N).idxOf m.firstSite
    let b := (N).idxOf m.lastSite
    change (P).lo e = min a b at low
    change (P).hi e = max a b at high
    change e=anchor ∨ (P).hi anchor<(P).lo e at selected
    change (min ((P).length-a) ((P).length-b) = (P).length-(P).hi anchor ∧ max ((P).length-a) ((P).length-b)=(P).length-(P).lo anchor) ∨
      (min ((P).length-a) ((P).length-b)=0 ∧ max ((P).length-a) ((P).length-b)<(P).length-(P).hi anchor)
    rcases selected with eq | inside
    · rw [eq] at low high
      exact Or.inl (by omega)
    · have far := spec.suffix e mem inside
      exact Or.inr (by omega)

end Seven.LegCut
