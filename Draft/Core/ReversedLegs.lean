module

public import Draft.Core.LegRunIndex

@[expose] public section

/-! # Reversing the order of a full choice of legs

Both ordered routes have the same arm vertices and the same directed
middle arcs. A run at positions i and j occurs at D−j and D−i in
the opposite order, including every run with a common pair of owners.
-/

namespace Seven.TreeLegs

open Finset

theorem reverse_nodes (u w : ℕ) (mid : List ℕ) : (u :: (mid++[w])).reverse=w :: (mid.reverse++[u]) := by
  simp

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    (legs : TreeLegs G K u w mid br)
local notation "N" => u :: (mid++[w])
local notation "B" => w :: (mid.reverse++[u])
local notation "D" => mid.length+1

include legs in
theorem backwards : TreeLegs G K w u mid.reverse br := by
  have form := reverse_nodes u w mid
  refine ⟨form ▸ legs.route.reverse,legs.right,legs.left,?_⟩
  cases br with
  | none =>
    obtain ⟨all,regular⟩ := legs.shape
    exact ⟨by simpa only [←form,List.toFinset_reverse] using all,fun z hz => regular z (List.mem_reverse.1 hz)⟩
  | some pair =>
    obtain ⟨b,p⟩ := pair
    obtain ⟨hb,hp,out,bp,branch,leaf,regular⟩ := legs.shape
    exact ⟨List.mem_reverse.2 hb,hp,by simpa only [←form,List.mem_reverse] using out,bp,branch,leaf,
      fun z hz => regular z (List.mem_reverse.1 hz)⟩

theorem idx_reverse {xs : List ℕ} (distinct : xs.Nodup) {z : ℕ} (hz : z ∈ xs) :
    xs.reverse.idxOf z=xs.length-1-xs.idxOf z := by
  have hi := List.idxOf_lt_length_of_mem hz
  have atZ := (List.getElem_eq_getElem_reverse hi).symm.trans (List.getElem_idxOf hi)
  exact (congrArg xs.reverse.idxOf atZ.symm).trans ((List.nodup_reverse.2 distinct).idxOf_getElem ..)

theorem arm_reversal (G : ArcPin.ArcSet) (nodes : List ℕ) (a : ℕ) : armOwner G nodes.reverse a=armOwner G nodes a := by
  classical
  simp only [armOwner,List.mem_reverse]

include legs in
theorem reversed_index {z : ℕ} (on : z ∈ N) : (B).idxOf z=(D)-(N).idxOf z := by
  rw [←reverse_nodes,idx_reverse legs.route.distinct on]
  simp only [List.length_cons,List.length_append,List.length_nil,Nat.add_sub_cancel]

theorem reversed_arms : legArms G K B=legArms G K N := by
  rw [←reverse_nodes]
  simp only [legArms,List.toFinset_reverse]

theorem reversed_pairs : legPairs G K B=legPairs G K N := by
  simp only [legPairs,reversed_arms (G:=G) (K:=K) (u:=u) (w:=w) (mid:=mid)]

variable (girth : Girth5 G)
local notation "P" => legs.runIndex girth
local notation "Q" => legs.backwards.runIndex girth

theorem reversed_ends {e : ℕ × ℕ} (mem : e ∈ (P).runs) :
    (Q).lo e=(D)-(P).hi e ∧ (Q).hi e=(D)-(P).lo e := by
  obtain ⟨_,ha,hb⟩ := mem_filter.1 (show e ∈ legPairs G K N from mem)
  have mirror {a : ℕ} (ha : a ∈ legArms G K N) : armPosition G B a=(D)-armPosition G N a := by
    unfold armPosition
    have equal : armOwner G B a=armOwner G N a := by rw [←reverse_nodes,arm_reversal]
    rw [equal,legs.reversed_index (armOwner_spec ha).1]
  have bound {a : ℕ} (ha : a ∈ legArms G K N) : armPosition G N a ≤ D := by
    have n := armPosition_lt ha
    change _ < (N).length at n
    simp only [List.length_append,List.length_cons,List.length_nil] at n
    omega
  change min (armPosition G B e.1) (armPosition G B e.2)=(D)-max (armPosition G N e.1) (armPosition G N e.2) ∧
    max (armPosition G B e.1) (armPosition G B e.2)=(D)-min (armPosition G N e.1) (armPosition G N e.2)
  rw [mirror ha,mirror hb]
  have a := bound ha
  have b := bound hb
  omega

private theorem reflected_cases {d b lo hi : ℕ} (bound : b≤d) (ordered : lo<hi)
    (cuts : (lo=0 ∧ hi<b) ∨ (b<lo ∧ hi=d) ∨ (lo=0 ∧ hi=d)) :
    (d-hi=0 ∧ d-lo<d-b) ∨ (d-b<d-hi ∧ d-lo=d) ∨ (d-hi=0 ∧ d-lo=d) := by
  rcases cuts with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr (Or.inr ⟨by omega,by omega⟩)

theorem reversed_full (old : (P).FullRuns) : (Q).FullRuns := by
  have scope : (Q).runs=(P).runs := reversed_pairs
  have size : (Q).length=D := by change mid.reverse.length+1=D; rw [List.length_reverse]
  have oldSize : (P).length=D := rfl
  cases br with
  | none =>
    refine ⟨fun _ e h => ?_,fun i bad => False.elim (Option.some_ne_none i bad.symm)⟩
    have member := scope ▸ h
    obtain ⟨lo,hi⟩ := old.1 rfl e member
    obtain ⟨a,b⟩ := legs.reversed_ends girth member
    rw [hi,oldSize,Nat.sub_self] at a
    rw [lo,Nat.sub_zero] at b
    exact ⟨a,b.trans size.symm⟩
  | some pair =>
    obtain ⟨b,q⟩ := pair
    have inPath : b ∈ N := by simp [legs.shape.1]
    refine ⟨fun bad => False.elim (Option.some_ne_none ((B).idxOf b) bad),fun i atI e h => ?_⟩
    have target := Option.some.inj (show some ((B).idxOf b)=some i from atI)
    rw [legs.reversed_index inPath] at target
    have member := scope ▸ h
    obtain ⟨a',b'⟩ := legs.reversed_ends girth member
    have numbered := List.idxOf_lt_length_of_mem inPath
    simp only [List.length_append,List.length_cons,List.length_nil] at numbered
    have ordered := (legs.runIndex girth).ordered e member
    have cuts := old.2 ((N).idxOf b) rfl e member
    rw [oldSize] at cuts
    rw [a',b',size,←target]
    exact reflected_cases (by omega) ordered cuts

end Seven.TreeLegs
