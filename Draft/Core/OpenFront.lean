module

public import Draft.Core.OpenWordPatch

@[expose] public section

/-!
# Exact front propagation for words with open arms

For any single assignment of the exterior and open arms, intersect all its
contact palettes at each path site. The successive neighbourhood unions
describe exactly the possible final colours. This lets state tables
certify an open word without supplying labels for every path position.
-/

namespace Seven.PathWord.OpenWord

open Finset

private def names (last : ℕ) (xs : List (ℕ × Bool)) := xs.map Prod.fst ++ [last]

private theorem first_mem (last : ℕ) (xs : List (ℕ × Bool)) : nextName last xs ∈ names last xs := by
  cases xs <;> simp [names,nextName]

def front (L : ℕ → Colours) : List (ℕ × Bool) → Colours → Colours
  | [],U => U
  | (v,s) :: xs,U => front L xs (spread s (U ∩ L v))

private def Walk (last : ℕ) (L : ℕ → Colours) (k : ℕ → Colour) : List (ℕ × Bool) → Prop
  | [] => k last ∈ L last
  | (v,s) :: xs => k v ∈ L v ∧ incident s (k v) (k (nextName last xs)) ∧ Walk last L k xs

private theorem walk_congr {last : ℕ} {L : ℕ → Colours} {f g : ℕ → Colour} {xs : List (ℕ × Bool)}
    (walk : Walk last L f xs) (same : ∀ v ∈ names last xs, g v = f v) : Walk last L g xs := by
  induction xs with
  | nil =>
    change g last ∈ L last
    rw [same last (by simp [names])]
    exact walk
  | cons x xs ih =>
    rcases x with ⟨v,s⟩
    have tail (w) (hw : w ∈ names last xs) : g w = f w := same w (List.mem_cons_of_mem _ hw)
    change g v ∈ L v ∧ incident s (g v) (g (nextName last xs)) ∧ _
    rw [same v List.mem_cons_self,tail _ (first_mem ..)]
    exact ⟨walk.1,walk.2.1,ih walk.2.2 tail⟩

private theorem front_iff (last : ℕ) (L : ℕ → Colours) (xs : List (ℕ × Bool))
    (nd : (names last xs).Nodup) (U : Colours) (c : Colour) :
    c ∈ front L xs U ∧ c ∈ L last ↔ ∃ k : ℕ → Colour,
      k (nextName last xs) ∈ U ∧ k last = c ∧ Walk last L k xs := by
  induction xs generalizing U with
  | nil =>
    change c ∈ U ∧ c ∈ L last ↔ ∃ k : ℕ → Colour, k last ∈ U ∧ k last = c ∧ k last ∈ L last
    exact ⟨fun h => ⟨fun _ => c,h.1,rfl,h.2⟩,fun ⟨_,inU,eq,yes⟩ => ⟨eq ▸ inU,eq ▸ yes⟩⟩
  | cons x xs ih =>
    rcases x with ⟨v,s⟩
    obtain ⟨away,tailNd⟩ := List.nodup_cons.1 nd
    rw [front,ih tailNd]
    constructor
    · rintro ⟨f,reach,lastC,rest⟩
      obtain ⟨a,allowed,step⟩ := mem_spread.1 reach
      let k := Function.update f v a
      have kept (w) (hw : w ∈ names last xs) : k w = f w :=
        Function.update_of_ne (fun (eq : w = v) => away (eq ▸ hw)) _ _
      have atV : k v = a := Function.update_self ..
      refine ⟨k,atV.symm ▸ (mem_inter.1 allowed).1,?_,atV.symm ▸ (mem_inter.1 allowed).2,?_,
        walk_congr rest kept⟩
      · exact (kept last (by simp [names])).trans lastC
      · rw [atV,kept _ (first_mem ..)]
        exact step
    · rintro ⟨k,inU,lastC,hit,step,rest⟩
      exact ⟨k,mem_spread.2 ⟨k v,mem_inter.2 ⟨inU,hit⟩,step⟩,lastC,rest⟩

private theorem walk_maps {last : ℕ} {L : ℕ → Colours} {f : ℕ → Colour}
    (xs : List (ℕ × Bool)) (w : Walk last L f xs) :
    QMap (bonds last xs) f ∧ ∀ i ∈ names last xs, f i ∈ L i := by
  induction xs with
  | nil =>
    exact ⟨qmap_empty,fun i hi => (List.mem_singleton.1 hi).symm ▸ w⟩
  | cons x xs ih =>
    rcases x with ⟨v,s⟩
    obtain ⟨map,labels⟩ := ih w.2.2
    exact ⟨qmap_bond.2 ⟨w.2.1,map⟩,fun i hi =>
      (List.mem_cons.1 hi).elim (fun eq => eq.symm ▸ w.1) (labels i)⟩

noncomputable def palette (W : OpenWord) (a : ℕ → Colour) (v : ℕ) : Colours := by
  classical
  exact univ.filter fun c => ∀ p ∈ W.contacts, p.1 = v → c ∈ p.2.labels a

/-- The graph-free input of the finite A/B/V front tables of §12. -/
def FrontCertificate (W : OpenWord) : Prop :=
  ∀ f : ℕ → Colour, QMap W.required f → ∃ a : ℕ → Colour,
    (∀ i, i ∉ W.openArms → a i = f i) ∧ QMap W.links a ∧
      ((front (W.palette a) W.path univ) ∩ W.palette a W.last).Nonempty

theorem certificate_of_front (W : OpenWord) (nd : (W.path.map Prod.fst ++ [W.last]).Nodup)
    (inside : ∀ p ∈ W.contacts, p.1 ∈ W.vertices) (tested : W.FrontCertificate) : W.Certificate := by
  intro f required
  obtain ⟨a,kept,links,c,atEnd⟩ := tested f required
  obtain ⟨k,_,_,walk⟩ := (front_iff W.last (W.palette a) W.path nd univ c).1 (mem_inter.1 atEnd)
  obtain ⟨map,labels⟩ := walk_maps W.path walk
  refine ⟨a,k,kept,links,map,?_⟩
  intro p hp
  have h := labels p.1 (List.mem_toFinset.1 (inside p hp))
  exact (mem_filter.1 h).2 p hp rfl

end Seven.PathWord.OpenWord
