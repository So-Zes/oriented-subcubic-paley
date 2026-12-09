module

public import Draft.Parts.Obst.Beta
public import Draft.Parts.Arcs.Patch

@[expose] public section

/-!
# The least graph without map and without member of the list: bridges and 2-edge-cuts

`Least A`: A is oriented, subcubic, contains no member of the list, has no map; every proper subset of A has a
map, and every such graph of smaller order without member of the list has a map.

* `Least.bridge`: a cut between two nonempty parts has at least two arcs.
* `Least.side`: a part P whose maps all give equal labels at a, a' contains `Forces true F a a'`
  (add the path a → z → a', take a member of the list, cut off z by the pivot lemma).
* `Least.two_cut`: every cut with two arcs has a side with at most one vertex.
-/
namespace Seven.Obst
open Seven

/-- no member of the list inside -/
def Free {V : Type*} [DecidableEq V] (A : Finset (V × V)) : Prop := ∀ S ⊆ A, ¬ Obstruction S

structure Least (A : Finset (ℕ × ℕ)) : Prop where
  ori : Oriented A
  sub : Subcubic A
  free : Free A
  nomap : ¬ Maps A
  proper : ∀ B ⊆ A, B ≠ A → Maps B
  ih : ∀ B : Finset (ℕ × ℕ), Oriented B → Subcubic B → (supp B).card < (supp A).card → Free B → Maps B

/-- the arc between u and w with sign r -/
def sa (r : Bool) (u w : ℕ) : ℕ × ℕ := if r then (u, w) else (w, u)

theorem sarc_iff_sa {A : Finset (ℕ × ℕ)} {r : Bool} {u w : ℕ} : SArc A r u w ↔ sa r u w ∈ A := by
  cases r <;> simp [SArc, sa]

theorem cut_side {A : Finset (ℕ × ℕ)} {X : Finset ℕ} {e : ℕ × ℕ} (he : e ∈ cut A X) :
    ∃ r u w, u ∈ X ∧ w ∉ X ∧ e = sa r u w := by
  obtain ⟨a, b⟩ := e
  rw [mem_cut] at he
  by_cases ha : a ∈ X
  · exact ⟨true, a, b, ha, fun hb => he.2 ⟨fun _ => hb, fun _ => ha⟩, rfl⟩
  · have hb : b ∈ X := by by_contra hb; exact he.2 ⟨fun h => absurd h ha, fun h => absurd h hb⟩
    exact ⟨false, b, a, hb, ha, rfl⟩

theorem sa_inj {X : Finset ℕ} {r r' : Bool} {u w u' w' : ℕ} (hu : u ∈ X) (_hw : w ∉ X) (_hu' : u' ∈ X)
    (hw' : w' ∉ X) (e : sa r u w = sa r' u' w') : r = r' ∧ u = u' ∧ w = w' := by
  cases r <;> cases r' <;> simp only [sa, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at e
  · exact ⟨rfl, e.2, e.1⟩
  · exact absurd (e.2 ▸ hu) hw'
  · exact absurd (e.1 ▸ hu) hw'
  · exact ⟨rfl, e.1, e.2⟩

theorem sa_mem_cut {A : Finset (ℕ × ℕ)} {X : Finset ℕ} {r : Bool} {u w : ℕ} (h : sa r u w ∈ A) (hu : u ∈ X)
    (hw : w ∉ X) : sa r u w ∈ cut A X := by
  rw [mem_cut]; refine ⟨h, ?_⟩; cases r <;> simp [sa, hu, hw]

theorem sa_nb {A : Finset (ℕ × ℕ)} {r : Bool} {u w : ℕ} (h : sa r u w ∈ A) : Nb A u w := by
  cases r
  · exact Or.inr h
  · exact Or.inl h

variable {A : Finset (ℕ × ℕ)}

theorem ne_of_mem_not_mem {B : Finset (ℕ × ℕ)} {e : ℕ × ℕ} (h : e ∈ A) (k : e ∉ B) : B ≠ A := by
  rintro rfl; exact k h

theorem Least.bridge (L : Least A) {X : Finset ℕ} (h1 : ∃ v ∈ supp A, v ∈ X) (h2 : ∃ v ∈ supp A, v ∉ X) :
    2 ≤ (cut A X).card := by
  by_contra c
  apply L.nomap
  obtain ⟨v, hv, hvX⟩ := h1
  obtain ⟨w, hw, hwX⟩ := h2
  obtain ⟨p, hp⟩ := mem_supp.1 hv
  obtain ⟨q, hq⟩ := mem_supp.1 hw
  refine maps_of_bridge (X := X) (L.proper _ inside_subset ?_) (L.proper _ del_subset ?_) (by omega)
  · rcases hq with hq | hq
    · exact ne_of_mem_not_mem hq (fun m => hwX (mem_inside.1 m).2.1)
    · exact ne_of_mem_not_mem hq (fun m => hwX (mem_inside.1 m).2.2)
  · rcases hp with hp | hp
    · exact ne_of_mem_not_mem hp (fun m => (mem_del.1 m).2.1 hvX)
    · exact ne_of_mem_not_mem hp (fun m => (mem_del.1 m).2.2 hvX)

/-- a part whose maps all agree at a, a' forces equal labels there -/
theorem Least.side (L : Least A) {P : Finset (ℕ × ℕ)} {X : Finset ℕ} {a a' : ℕ} (hP : P ⊆ A)
    (sX : supp P ⊆ X) (ha : a ∈ X) (ha' : a' ∈ X) (da : deg P a ≤ 2) (da' : deg P a' ≤ 2) (ne : a ≠ a')
    (card : X.card + 1 < (supp A).card) (eq : ∀ g, QMap P g → g a = g a') :
    ∃ F ⊆ P, Forces true F a a' := by
  obtain ⟨z, hz⟩ := exists_fresh (supp A ∪ X)
  have zA : z ∉ supp A := fun m => hz (Finset.mem_union_left _ m)
  have zX : z ∉ X := fun m => hz (Finset.mem_union_right _ m)
  have zP : z ∉ supp P := fun m => zX (sX m)
  have za : z ≠ a := fun e => zX (e ▸ ha)
  have za' : z ≠ a' := fun e => zX (e ▸ ha')
  let J := P ∪ {(a, z), (z, a')}
  have oP : Oriented P := L.ori.mono hP
  have oJ : Oriented J := by
    intro u v h k
    simp only [J, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h k
    have n1 : ∀ x, (x, z) ∉ P := fun x m => zP (right_mem_supp m)
    have n2 : ∀ x, (z, x) ∉ P := fun x m => zP (left_mem_supp m)
    rcases h with h | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases k with k | ⟨e3, e4⟩ | ⟨e3, e4⟩
    · exact oP _ _ h k
    · rw [e4] at h; exact n2 _ h
    · rw [e3] at h; exact n1 _ h
    · rw [e2] at k; exact n2 _ k
    all_goals first
      | omega
      | (rw [e1] at k; exact n1 _ k)
  have dJ : Subcubic J := by
    intro v
    refine (deg_union_le _ _ v).trans ?_
    rw [deg_insert (by simp; omega), deg_singleton]
    have hPv := (deg_mono hP v).trans (L.sub v)
    have dz0 : deg P z = 0 := deg_eq_zero.2 zP
    by_cases hv : v = z
    · rw [hv]; split_ifs <;> omega
    by_cases e : v = a
    · rw [e]; split_ifs <;> omega
    by_cases e' : v = a'
    · rw [e']; split_ifs <;> omega
    split_ifs <;> omega
  have cJ : (supp J).card < (supp A).card := by
    have : supp J ⊆ insert z X := by
      intro v hv
      simp only [J, supp_union, supp_insert, supp_singleton, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hv
      rcases hv with m | hv
      · exact Finset.mem_insert_of_mem (sX m)
      · have hv' : v = a ∨ v = z ∨ v = a' := by omega
        rcases hv' with e | e | e <;> rw [e]
        · exact Finset.mem_insert_of_mem ha
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem ha'
    have := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem zX] at this
    omega
  have nJ : ¬ Maps J := by
    rintro ⟨h, hh⟩
    have e := eq h (hh.mono Finset.subset_union_left)
    have p1 := hh (a, z) (by simp [J])
    have p2 := hh (z, a') (by simp [J])
    exact (exists_mid_iff.1 ⟨_, p1, p2⟩) e
  have : ¬ Free J := fun f => nJ (L.ih J oJ dJ cJ f)
  simp only [Free, not_forall, not_not] at this
  obtain ⟨S, hS, ob⟩ := this
  have zS : z ∈ supp S := by
    by_contra zS
    apply L.free S _ ob
    intro e he
    rcases Finset.mem_union.1 (hS he) with m | m
    · exact hP m
    · simp at m
      rcases m with rfl | rfl
      · exact absurd (right_mem_supp he) zS
      · exact absurd (left_mem_supp he) zS
  have dz : deg S z ≤ 2 := by
    refine (deg_mono hS z).trans ((deg_union_le _ _ z).trans ?_)
    rw [deg_eq_zero.2 zP, deg_insert (by simp; omega), deg_singleton]; split_ifs <;> omega
  obtain ⟨u, u', h1, h2, f⟩ := obs_pivot ob (oJ.mono hS) zS dz
  have hu : u = a := by
    rcases Finset.mem_union.1 (hS h1) with m | m
    · exact absurd (right_mem_supp m) zP
    · simp at m; omega
  have hu' : u' = a' := by
    rcases Finset.mem_union.1 (hS h2) with m | m
    · exact absurd (left_mem_supp m) zP
    · simp at m; omega
  subst hu hu'
  refine ⟨del S {z}, ?_, f⟩
  intro e he
  rw [mem_del] at he
  rcases Finset.mem_union.1 (hS he.1) with m | m
  · exact m
  · simp at m; rcases m with rfl | rfl
    · exact absurd (Finset.mem_singleton_self z) he.2.2
    · exact absurd (Finset.mem_singleton_self z) he.2.1

/-- a vertex with two arcs into the other side of a cut with two arcs -/
theorem Least.no_double (L : Least A) {X : Finset ℕ} (hX : X ⊆ supp A) (h2 : 2 ≤ X.card)
    (hc : (cut A X).card = 2) {u w w' : ℕ} (hu : u ∈ X) (hw : w ∉ X) (hw' : w' ∉ X) (ne : w ≠ w')
    (n : Nb A u w) (n' : Nb A u w') : False := by
  have k := cut_erase L.ori hu
  have dg := L.sub u
  rw [deg_eq_card_nbs L.ori] at dg k
  have sub : insert w (insert w' (nbs A u ∩ X)) ⊆ nbs A u := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_inter] at hv
    rcases hv with rfl | rfl | hv
    · simpa using n
    · simpa using n'
    · exact hv.1
  have c := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp [ne, hw]), Finset.card_insert_of_notMem (by simp [hw'])] at c
  have b := L.bridge (X := X.erase u) ?_ ⟨u, hX hu, Finset.notMem_erase u X⟩
  · omega
  · obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne h2 u
    exact ⟨v, hX hv, Finset.mem_erase.2 ⟨hvu, hv⟩⟩

end Seven.Obst
