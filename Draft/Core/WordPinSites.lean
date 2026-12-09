module

public import Draft.Core.LegReductionData
public import Draft.Core.WordFixedSites

@[expose] public section

/-! # The physical sites touched by the chosen pins

The middle of a chosen pin touches only its recorded path site.
The admissibility bounds therefore apply to the actual vertex of the
word, in either orientation of the selected path.
-/

namespace Seven.RunIndex.Selection

variable {ι : Type*} {P : RunIndex ι} (sel : P.Selection)

theorem allowed_interior {i : ℕ} (ok : sel.range.Allows i) : 0 < i ∧ i<sel.extent := by
  cases sel with
  | full =>
    cases h : P.branch with
    | none => simpa only [range,h,PinRange.Allows,extent] using ok
    | some b =>
      change (match P.branch with | none => PinRange.fullPath P.length | some b => .fork P.length b).Allows i at ok
      rw [h] at ok
      exact ⟨ok.1,ok.2.1⟩
  | left e s =>
    change 0 < i ∧ i+2≤P.lo e at ok
    have ordered := P.ordered e s.member
    exact ⟨ok.1,show i<P.hi e by omega⟩
  | right e s =>
    change 0 < i ∧ i+2≤P.length-P.hi e at ok
    have ordered := P.ordered e s.member
    have bound := P.bound e s.member
    exact ⟨ok.1,show i<P.length-P.lo e by omega⟩

end Seven.RunIndex.Selection

namespace Seven.LegCut

open Finset InducedClusters PathWord

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph)
local notation "R" => reduction T ctx d clean hK oH dH same
local notation "B" => slots T ctx

include ctx d clean in
theorem kept_owner {m : LegMove} (hm : m ∈ T.family.moves) (side : Bool) {v : ℕ} (site : v ∈ sites sel)
    (near : Nb G (m.keep side) v) : v=m.keptSite side := by
  have M := T.family.valid m hm
  rcases M.shape with ⟨eq,names,_,_,star⟩ | ⟨run,_,_⟩
  · have only (nb : Nb G m.first v) : v=m.firstSite := by
      rcases (star.nb v).1 nb with h | h | h
      · exact h
      · exact False.elim (M.leftOut (mem_union_left _ (h ▸ site)))
      · exact False.elim (M.rightOut (mem_union_left _ (h ▸ site)))
    cases side with
    | false =>
      change Nb G m.last v at near
      exact (only (eq.symm ▸ near)).trans names
    | true => exact only near
  · obtain ⟨a,b⟩ := run.only_sites clean ctx.oriented d ctx.tree
    have inside := (zone sel).sites site
    cases side with
    | false => exact b v inside near
    | true => exact a v inside near

theorem pin_owns {ps : List ArcPin} (ok : (R).Admissible ps) {p : ArcPin} (hp : p ∈ ps)
    {v : ℕ} (site : v ∈ sites sel) (near : Nb G p.middle v) : (R).position p=pos sel v := by
  obtain ⟨m,hm,rfl⟩ := (B).source (mem_sdiff.1 (ok.usable p hp)).1
  change Nb G (m.pin (head sel m)).middle v at near
  rw [LegMove.middle_keep] at near
  have own := kept_owner T ctx d clean hm (head sel m) site near
  exact ((B).pin_position hm).trans (congrArg (pos sel) own.symm)

theorem pinned_range {ps : List ArcPin} (ok : (R).Admissible ps) {p : ArcPin} (hp : p ∈ ps)
    {v : ℕ} (site : v ∈ sites sel) (near : Nb G p.middle v) : sel.range.Allows (pos sel v) := by
  rw [←pin_owns T ctx d clean hK oH dH same ok hp site near]
  exact ok.position p hp

theorem pinned_distance {ps : List ArcPin} (ok : (R).Admissible ps) {p q : ArcPin} (hp : p ∈ ps) (hq : q ∈ ps)
    {v t : ℕ} (hv : v ∈ sites sel) (ht : t ∈ sites sel) (near : Nb G p.middle v) (far : Nb G q.middle t)
    (different : pos sel v≠pos sel t) : 2≤Nat.dist (pos sel v) (pos sel t) := by
  have pv := pin_owns T ctx d clean hK oH dH same ok hp hv near
  have qt := pin_owns T ctx d clean hK oH dH same ok hq ht far
  have distinct : p≠q := fun e => different (pv.symm.trans ((congrArg (R).position e).trans qt))
  let : Std.Symm (fun a b : ArcPin => 2≤Nat.dist ((R).position a) ((R).position b)) :=
    ⟨fun a b h => (Nat.dist_comm ((R).position a) ((R).position b)) ▸ h⟩
  rw [←pv,←qt]
  exact ok.spaced.forall hp hq distinct

end Seven.LegCut
