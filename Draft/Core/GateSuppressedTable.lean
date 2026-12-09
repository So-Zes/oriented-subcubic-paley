module

public import Draft.Core.GateBetaSuppression
public import Draft.Core.GateSlotTransport

@[expose] public section

/-! # The checked row for an elementary gate after suppressing a direct beta tip -/

namespace Seven.GateTable

private def misses (z : ℕ) : Rule → Bool
  | .direct x y | .port _ x y _ => decide (x≠z ∧ y≠z)

private theorem misses_sound {r : Rule} {z : ℕ} (h : misses z r=true) : r.missesSite z := by
  cases r <;> change _ ≠ z ∧ _ ≠ z <;> exact of_decide_eq_true h

structure Suppression where
  previous : ℕ
  removed : ℕ
  next : ℕ
  tipSlot : ℕ
  order : GateRenaming

def Suppression.shortRules (a : Suppression) (rules : List Rule) : List Rule :=
  .port .mark a.next a.previous a.tipSlot :: rules.filter (misses a.removed)

def Suppression.check (a : Suppression) (ks kt : List Kind) (src dst : List Rule) : Bool :=
  decide (a.previous≠a.removed ∧ a.next≠a.removed) &&
    a.order.valid src (a.shortRules dst) && a.order.respects ks kt &&
    dst.all fun r => decide (r ∈ tipRules a.previous a.removed a.next a.tipSlot) || misses a.removed r

/-- Each source exception comes with its index in the destination list. -/
def imagesHit (f : ℕ → ℕ) (src dst : List ℕ) (addresses : Array ℕ) : Bool :=
  let s := src.toArray
  let d := dst.toArray
  (List.range src.length).all fun i => decide (d[addresses[i]!]? = some (f s[i]!))

theorem imagesHit_mem {f : ℕ → ℕ} {src dst : List ℕ} {addresses : Array ℕ}
    (checked : imagesHit f src dst addresses=true) (x : ℕ) (member : x ∈ src) : f x ∈ dst := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.1 member
  have use := of_decide_eq_true (List.all_eq_true.1 checked i (List.mem_range.2 hi))
  have idx : i < src.toArray.size := by simpa using hi
  rw [getElem!_pos src.toArray i idx,List.getElem_toArray,List.getElem?_toArray] at use
  exact List.mem_of_getElem? use

theorem Covers.mono_bad {ks : List Kind} {rs : List Rule} {a b : List ℕ}
    (h : Covers ks rs a) (sub : ∀ w ∈ a, w ∈ b) : Covers ks rs b :=
  fun O zero away => h O zero (fun mem => away (sub _ mem))

theorem Suppression.covers {ks kt : List Kind} {src dst : List Rule} (a : Suppression) (geometry : a.check ks kt src dst=true)
    {firstBad lastBad : List ℕ} (cover : Covers ks src firstBad)
    (sent : ∀ w ∈ firstBad, a.order.wordBack ks kt w ∈ lastBad) :
    Covers kt dst lastBad := by
  obtain ⟨hyp,listed⟩ := Bool.and_eq_true_iff.1 geometry
  obtain ⟨hyp,order⟩ := Bool.and_eq_true_iff.1 hyp
  obtain ⟨ne,valid⟩ := Bool.and_eq_true_iff.1 hyp
  have distinct := of_decide_eq_true ne
  have lifted := a.order.covered cover valid order sent
  apply lifted.expand_tip distinct.1 distinct.2 List.mem_cons_self
  intro r hr
  rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 listed r hr) with tip | outside
  · exact Or.inl (of_decide_eq_true tip)
  · exact Or.inr ⟨List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hr,outside⟩),misses_sound outside⟩

end Seven.GateTable
