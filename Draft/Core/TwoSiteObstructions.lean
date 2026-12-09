module

public import Draft.Core.TwoSiteTransfer
public import Draft.Core.TwoSiteModels
public import Draft.Core.FourMarks

@[expose] public section

/-!
# Two adjacent sites and at most four marked arms

A long obstruction requires six marks. A small obstruction with fewer
than four cannot be present by the four-mark theorem. If it uses exactly
four, all four contacts occur in the named frame of the finite check.
This includes two mixed leaves of opposite types.
-/

namespace Seven.TwoSites
open PairTable MarkTable ChainEnds

/-- A pair of adjacent vertices which receive the contacts of all the marked arms. -/
structure Attached (S G M : Finset (ℕ × ℕ)) (z : (ℕ × ℕ) → ℕ) (site : Bool → ℕ) : Prop where
  distinct : Function.Injective site
  fresh : ∀ b, site b ∉ supp S
  apart : ∀ e ∈ M, ∀ b, z e ≠ site b
  pair : Nb G (site false) (site true)
  contact : ∀ e ∈ M, ∃ b, Nb G (z e) (site b)

theorem Attached.restrict {A S G M : Finset (ℕ × ℕ)} {z : (ℕ × ℕ) → ℕ} {v : Bool → ℕ}
    (h : Attached A G M z v) (sub : S ⊆ A) : Attached S G (S ∩ M) z v :=
  ⟨h.distinct,fun b hv => h.fresh b (supp_mono sub hv),fun e he => h.apart e (Finset.mem_inter.1 he).2,
    h.pair,fun e he => h.contact e (Finset.mem_inter.1 he).2⟩

private theorem active_name {l : List Edge} {g : Fin 8 → ℕ} (i : Fin 8) (hi : i ∈ supp l.toFinset) :
    g i ∈ supp (arcsOf g l) := by
  obtain ⟨j,nb⟩ := mem_supp.1 hi
  rcases nb with nb | nb
  · exact fst_mem_supp (mem_copy.2 ⟨(i,j),List.mem_toFinset.1 nb,rfl⟩)
  · exact snd_mem_supp (mem_copy.2 ⟨(j,i),List.mem_toFinset.1 nb,rfl⟩)

theorem no_model {l : List Edge} {S G M : Finset (ℕ × ℕ)} {z : (ℕ × ℕ) → ℕ} {v : Bool → ℕ}
    (shape : Shape l) (copy : Copy l S) (marks : MarkedCopy S G M z) (a : Attached S G M z v)
    (girth : Girth5 G) (sep : NoSharedPentagon G) (few : M.card ≤ 4) : False := by
  have enough := model_four_marks shape copy marks girth sep
  have size : M.card = 4 := by omega
  obtain ⟨g,ig,rfl⟩ := copy
  let φ (e : Edge) := (g e.1,g e.2)
  let ms := l.filter fun p => φ p ∈ M
  have mem {p : Edge} : p ∈ ms ↔ p ∈ l ∧ φ p ∈ M := by simp [ms]
  have sub : ms.Sublist l := List.filter_sublist
  have nd := (shape_nodup shape).sublist sub
  have distinct : Set.InjOn φ ↑ms.toFinset := by
    intro p hp q hq eq
    exact inj_edge ig (sub.subset (List.mem_toFinset.1 hp)) (sub.subset (List.mem_toFinset.1 hq)) eq
  have image : ms.toFinset.image φ = M := by
    ext e
    constructor
    · rintro he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.1 he
      exact (mem.1 (List.mem_toFinset.1 hp)).2
    · intro he
      obtain ⟨p,hp,rfl⟩ := mem_copy.1 (marks.subset he)
      exact Finset.mem_image.2 ⟨p,List.mem_toFinset.2 (mem.2 ⟨hp,he⟩),rfl⟩
  have len : ms.length = 4 := by
    rw [← image,Finset.card_image_of_injOn distinct,List.toFinset_card_of_nodup nd] at size
    exact size
  let edge (i : Fin 4) := φ (ms.get ⟨i.val,by omega⟩)
  let c (i : Fin 4) := z (edge i)
  have marked (i : Fin 4) : edge i ∈ M := (mem.1 (List.getElem_mem (by omega : i.val < ms.length))).2
  have ic : Function.Injective c := by
    intro i j eq
    have same := marks.separate (marked i) (marked j) eq
    exact Fin.ext (nd.getElem_inj_iff.1 (distinct (List.mem_toFinset.2 (List.getElem_mem (by omega : i.val < ms.length)))
      (List.mem_toFinset.2 (List.getElem_mem (by omega : j.val < ms.length))) same))
  have oldEdges (p : Edge) (hp : p ∈ old l ms) : Nb G (g p.1) (g p.2) := by
    obtain ⟨inside,missing⟩ : p ∈ l ∧ p ∉ ms := by simpa [old] using hp
    exact Or.inl (marks.old (Finset.mem_sdiff.2 ⟨mem_copy.2 ⟨p,inside,rfl⟩,fun m => missing (mem.2 ⟨inside,m⟩)⟩))
  have newEdges (j : Fin 4) (p : Edge) (hp : ms[j.val]? = some p) :
      Nb G (g p.1) (c j) ∧ Nb G (c j) (g p.2) := by
    obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.1 hp
    exact marks.legs _ (marked j)
  obtain ⟨j,hj,geo,closed⟩ := frame_exists g c v sub len ig ic a.distinct
    (fun i hi t eq => marks.fresh _ (marked t) (show c t ∈ supp (arcsOf g l) by
      rw [← eq]; exact active_name i hi))
    (fun i hi t eq => a.fresh t (show v t ∈ supp (arcsOf g l) by
      rw [← eq]; exact active_name i hi))
    (fun i t => a.apart _ (marked i) t) oldEdges newEdges a.pair (fun i => a.contact _ (marked i))
  exact (shape_blocked shape sub len j hj).elim (fun no => no (geo girth)) (fun no => no (closed sep))

theorem obstruction_free {A G M : Finset (ℕ × ℕ)} {z : (ℕ × ℕ) → ℕ} {v : Bool → ℕ}
    (marks : MarkedCopy A G M z) (a : Attached A G M z v)
    (girth : Girth5 G) (sep : NoSharedPentagon G) (few : M.card ≤ 4) : ∀ S ⊆ A, ¬ Obstruction S := by
  intro S sub bad
  have bound : (S ∩ M).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans few
  rcases obstruction_models bad with long | ⟨l,model,copy⟩
  · have lo := Cap.six_marks long (marks.restrict sub) girth sep
    omega
  · exact no_model model copy (marks.restrict sub) (a.restrict sub) girth sep bound

end Seven.TwoSites
