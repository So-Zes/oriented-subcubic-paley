module

public import Draft.Core.ArcRequest

@[expose] public section

/-!
# The two-request surgery for good-oriented runs

The requests need not have disjoint endpoints. When two requests meet at
a retained vertex, two different original neighbours there were deleted.
-/

namespace Seven
namespace RunTable

variable {G : Finset (ℕ × ℕ)} {X : Finset ℕ} {e f : ℕ × ℕ} {h : Fin 4 → ℕ}

/-- The undirected detour replacing one prescribed arc. -/
structure ThreePath {V : Type*} (G : Finset (V × V)) (e : V × V) (a b : V) : Prop where
  start : Nb G e.1 a
  middle : Nb G a b
  finish : Nb G b e.2

/-- The paths represented by the two requested arcs have disjoint interiors
in the deleted shore. Either path can be followed against its orientation. -/
structure Detours (G : Finset (ℕ × ℕ)) (X : Finset ℕ) (e f : ℕ × ℕ) (h : Fin 4 → ℕ) : Prop where
  inj : Function.Injective h
  inside : ∀ i, h i ∈ X
  exterior : e.1 ∉ X ∧ e.2 ∉ X ∧ f.1 ∉ X ∧ f.2 ∉ X
  first : ThreePath G e (h 0) (h 1)
  second : ThreePath G f (h 2) (h 3)

theorem ThreePath.separated {a b : ℕ} (path : ThreePath G e a b) (girth : Girth5 G)
    (xb : e.1 ≠ b) (ay : a ≠ e.2) : e.1 ≠ e.2 ∧ ¬ Nb G e.1 e.2 := by
  refine ⟨fun eq => girth.three _ _ _ path.start path.middle (by simpa only [eq] using path.finish.symm), ?_⟩
  exact fun m => girth.four _ _ _ _ xb ay path.start path.middle path.finish m.symm

/-- Two distinct deleted neighbours leave two free incidences at a retained port. -/
theorem two_slots {v p q : ℕ} (o : Oriented G) (d : Subcubic G) (out : v ∉ X)
    (hp : p ∈ X) (hq : q ∈ X) (pq : p ≠ q) (vp : Nb G v p) (vq : Nb G v q) :
    deg (del G X) v ≤ 1 := by
  have free : 1 < (nbs G v ∩ X).card := Finset.one_lt_card.2
    ⟨p, Finset.mem_inter.2 ⟨mem_nbs.2 vp, hp⟩, q, Finset.mem_inter.2 ⟨mem_nbs.2 vq, hq⟩, pq⟩
  have := deg_del o out
  have := d v
  omega

/-- The actual support of the surgery lies in the exterior, including ports
that became isolated after the deletion. -/
theorem Detours.support (paths : Detours G X e f h) :
    supp (insert e (insert f (del G X))) ⊆ supp G \ X := by
  obtain ⟨u,v⟩ := e
  obtain ⟨a,b⟩ := f
  rw [supp_insert, supp_insert]
  refine Finset.union_subset (Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 ?_))
    (Finset.union_subset (Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 ?_)) supp_del)
  · exact Finset.mem_sdiff.2 ⟨paths.first.start.left_mem, paths.exterior.1⟩
  · exact Finset.mem_sdiff.2 ⟨paths.first.finish.right_mem, paths.exterior.2.1⟩
  · exact Finset.mem_sdiff.2 ⟨paths.second.start.left_mem, paths.exterior.2.2.1⟩
  · exact Finset.mem_sdiff.2 ⟨paths.second.finish.right_mem, paths.exterior.2.2.2⟩

theorem Detours.smaller (paths : Detours G X e f h) :
    (supp (insert e (insert f (del G X)))).card < (supp G).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.2
  refine ⟨paths.support.trans Finset.sdiff_subset, fun eq => ?_⟩
  have inside := paths.first.start.right_mem
  rw [← eq] at inside
  exact (Finset.mem_sdiff.1 (paths.support inside)).2 (paths.inside 0)

/-- The surgery stays oriented and subcubic even if one exterior vertex is
used by both detours. -/
theorem Detours.legal (paths : Detours G X e f h) (o : Oriented G) (d : Subcubic G) (girth : Girth5 G)
    (noReverse : (e.2,e.1) ≠ f) :
    Oriented (insert e (insert f (del G X))) ∧ Subcubic (insert e (insert f (del G X))) := by
  obtain ⟨ue, ve, uf, vf⟩ := paths.exterior
  have E := paths.first.separated girth (fun eq => ue (eq.symm ▸ paths.inside 1))
    (fun eq => ve (eq ▸ paths.inside 0))
  have F := paths.second.separated girth (fun eq => uf (eq.symm ▸ paths.inside 3))
    (fun eq => vf (eq ▸ paths.inside 2))
  refine ⟨oriented_insert.2 ⟨E.1, ?_, oriented_insert.2 ⟨F.1, ?_, o.del X⟩⟩, ?_⟩
  · intro m
    exact (Finset.mem_insert.1 m).elim noReverse (fun old => E.2 (Or.inr (del_subset old)))
  · exact fun old => F.2 (Or.inr (del_subset old))
  · have step := subcubic_insert_ports (d.del X) F.1
      (deg_del_le_two o d uf (paths.inside 2) paths.second.start)
      (deg_del_le_two o d vf (paths.inside 3) paths.second.finish.symm)
    have room {v : ℕ} {i : Fin 4} (outside : v ∉ X) (edge : Nb G v (h i))
        (i2 : i ≠ 2) (i3 : i ≠ 3) : deg (insert f (del G X)) v ≤ 2 := by
      have inc : deg (insert f (del G X)) v ≤
          (if f.1 = v then 1 else 0) + (if f.2 = v then 1 else 0) + deg (del G X) v :=
        deg_insert_le (del G X) f.1 f.2 v
      by_cases fv : f.1 = v
      · have other : f.2 ≠ v := fun eq => F.1 (fv.trans eq.symm)
        have one := two_slots o d outside (paths.inside i) (paths.inside 2)
          (fun eq => i2 (paths.inj eq)) edge (fv ▸ paths.second.start)
        simp only [ite_eq_left fv, ite_eq_right other] at inc
        omega
      · by_cases endv : f.2 = v
        · have one := two_slots o d outside (paths.inside i) (paths.inside 3)
            (fun eq => i3 (paths.inj eq)) edge (endv ▸ paths.second.finish.symm)
          simp only [ite_eq_left endv, ite_eq_right fv] at inc
          omega
        · have one := deg_del_le_two o d outside (paths.inside i) edge
          simp only [ite_eq_right fv, ite_eq_right endv] at inc
          omega
    exact subcubic_insert_ports step E.1 (room ue paths.first.start (by decide) (by decide))
      (room ve paths.first.finish.symm (by decide) (by decide))

end RunTable
end Seven
