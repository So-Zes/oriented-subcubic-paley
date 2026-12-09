module

public import Draft.Core.ForkOccupancy

@[expose] public section

/-! # The three possible pairs of effective forbidden runs

Two runs cannot charge the same internal site: there is one arm there,
and the physical arm sets of distinct moves are disjoint. Consequently
two forbidden runs either use the two opposite branch neighbours, or
at least one of them spans the whole route.
-/

namespace Seven.LegCut

open Finset

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (C : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K)
local notation "I" => legs.runIndex girth

include ctx in
theorem unique_inner {m t : LegMove} (hm : m ∈ C.family.moves) (ht : t ∈ C.family.moves) (a c : Bool)
    {i : ℕ} (positive : 0 < i) (end' : i<(I).length) (first : pos sel (m.keptSite a)=i) (last : pos sel (t.keptSite c)=i) :
    m=t := by
  have one := (kept_at C hm a).1
  have two := (kept_at C ht c).1
  rw [first] at one
  rw [last] at two
  have eq := card_le_one.1 (one_slot sel ctx positive end') _ one _ two
  exact C.family.private_arms m hm t ht _ (m.kept_arm a) (eq.symm ▸ t.kept_arm c)

noncomputable def ends (sel : (legs.runIndex girth).Selection) (m : LegMove) : ℕ × ℕ :=
  (min (pos sel m.firstSite) (pos sel m.lastSite),max (pos sel m.firstSite) (pos sel m.lastSite))

private theorem touched {m : LegMove} {i : ℕ} (eq : (ends sel m).1=i ∨ (ends sel m).2=i) :
    ∃ s, pos sel (m.keptSite s)=i := by
  change min (pos sel m.firstSite) (pos sel m.lastSite)=i ∨ max (pos sel m.firstSite) (pos sel m.lastSite)=i at eq
  rcases le_total (pos sel m.firstSite) (pos sel m.lastSite) with h | h
  · rw [min_eq_left h,max_eq_right h] at eq
    exact eq.elim (fun k => ⟨true,k⟩) (fun k => ⟨false,k⟩)
  · rw [min_eq_right h,max_eq_left h] at eq
    exact eq.elim (fun k => ⟨false,k⟩) (fun k => ⟨true,k⟩)

include ctx in
theorem two_runs (d : Subcubic G) (clean : NoGoodRun G K) {D b : ℕ} (range : sel.range=.fork D b)
    {m t : LegMove} (hm : m ∈ C.family.moves) (ht : t ∈ C.family.moves) (ne : m≠t)
    (mr : m.first≠m.last) (tr : t.first≠t.last) (fb : ¬sel.range.Allows (place sel m)) (ft : ¬sel.range.Allows (place sel t))
    (left : 1<b) (right : b+1<D) :
    (ends sel m=(0,b-1) ∧ ends sel t=(b+1,D)) ∨ (ends sel t=(0,b-1) ∧ ends sel m=(b+1,D)) ∨
    ends sel m=(0,D) ∨ ends sel t=(0,D) := by
  obtain ⟨len,_,_,_⟩ := fork_indices range
  have kinds {n : LegMove} (hn : n ∈ C.family.moves) (r : n.first≠n.last) (bar : ¬sel.range.Allows (place sel n)) :
      ends sel n=(0,b-1) ∨ ends sel n=(b+1,D) ∨ ends sel n=(0,D) := by
    rcases fork_run C ctx d clean range hn r bar with ⟨a,c⟩ | ⟨a,c⟩ | ⟨a,c⟩
    exacts [Or.inl (Prod.ext a c),Or.inr (Or.inl (Prod.ext a c)),Or.inr (Or.inr (Prod.ext a c))]
  have shared {i : ℕ} (lo : 0 < i) (hi : i<D) (em : (ends sel m).1=i ∨ (ends sel m).2=i)
      (et : (ends sel t).1=i ∨ (ends sel t).2=i) : False := by
    obtain ⟨s,a⟩ := touched em
    obtain ⟨r,c⟩ := touched et
    exact ne (unique_inner C ctx hm ht s r lo (len ▸ hi) a c)
  rcases kinds hm mr fb with l | r | span
  · rcases kinds ht tr ft with l' | r' | span
    · exact False.elim (shared (i:=b-1) (by omega) (by omega) (Or.inr (congrArg Prod.snd l)) (Or.inr (congrArg Prod.snd l')))
    · exact Or.inl ⟨l,r'⟩
    · exact Or.inr (Or.inr (Or.inr span))
  · rcases kinds ht tr ft with l' | r' | span
    · exact Or.inr (Or.inl ⟨l',r⟩)
    · exact False.elim (shared (i:=b+1) (by omega) right (Or.inl (congrArg Prod.fst r)) (Or.inl (congrArg Prod.fst r')))
    · exact Or.inr (Or.inr (Or.inr span))
  · exact Or.inr (Or.inr (Or.inl span))

end Seven.LegCut
