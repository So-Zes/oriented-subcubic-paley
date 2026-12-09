module

public import Draft.Core.CapLengths
public import Draft.Core.CapTriangles

@[expose] public section

/-! # Distinct physical moves counted on one cap

Each positive counted width names one replacement. Its underlying shore
edge determines the cap index. A counted single lies on a spoke without
two aligned common neighbours, including the two sides of a beta tip.
-/

namespace Seven

open Finset

namespace Theta

/-- A positive width contributes one pin at an eligible spoke or axis. -/
def countsSlot (long : Bool) (i : Fin 6) (width : Fin 3) : Bool :=
  decide (0 < width.val) && (if i.val < 4 then true else if long then true
    else decide (i.val = 4 ∧ width.val = 2))

theorem slot_conditions : ∀ (long : Bool) (i : Fin 6) (width : Fin 3),
    countsSlot long i width = true →
      (i ≠ 5 ∨ long = true) ∧ 0 < width.val ∧ (width.val ≠ 2 → i.val < 4 ∨ long = true) := by
  decide +kernel

def countedAt (long : Bool) (w : Fin 6 → Fin 3) (i : Fin 6) : Bool :=
  countsSlot long i (w i)

theorem count_keys : ∀ (long : Bool) (a b c d e f : Fin 3),
    (Finset.univ.filter (fun i : Fin 6 => countedAt long ![a,b,c,d,e,f] i)).card=counted long a b c d e f := by
  decide +kernel

theorem count_function (long : Bool) (w : Fin 6 → Fin 3) :
    (Finset.univ.filter (fun i : Fin 6 => countedAt long w i)).card=counted long (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) := by
  have eq : ![w 0,w 1,w 2,w 3,w 4,w 5]=w := by funext i; fin_cases i <;> rfl
  simpa only [eq] using count_keys long (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)

end Theta

namespace CapFrame

variable {G E H : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}
variable (C : CapFrame E) (o : Oriented G) (legal : Oriented F.graph)

noncomputable def keys : Finset (Fin 6) := univ.filter (fun i => Theta.countedAt C.long (C.cost o legal) i)

theorem key_info {i : Fin 6} (hi : i ∈ C.keys o legal) :
    C.active i ∧ 0<(C.cost o legal i).val ∧
      ((C.cost o legal i).val≠2 → i.val<4 ∨ C.long=true) := by
  exact Theta.slot_conditions C.long i (C.cost o legal i) (mem_filter.1 hi).2

theorem positive_move {i : Fin 6} (sub : E ⊆ F.graph) (live : C.active i) (positive : 0<(C.cost o legal i).val) :
    ∃ m ∈ F.moves, Endpoints m.old (C.edge i).1 (C.edge i).2 ∧
      ((C.cost o legal i).val=2 ↔ m.first≠m.last) := by
  obtain ⟨_,_,info⟩ := MoveFamily.path_data o legal ((C.edge_present i live).mono sub)
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos positive)
  obtain ⟨m,hm,atEdge,_,width⟩ := info a ha
  exact ⟨m,hm,atEdge,width⟩

theorem key_move {i : Fin 6} (sub : E ⊆ F.graph) (hi : i ∈ C.keys o legal) :
    ∃ m ∈ F.moves, Endpoints m.old (C.edge i).1 (C.edge i).2 ∧
      ((C.cost o legal i).val=2 ↔ m.first≠m.last) :=
  C.positive_move o legal sub (C.key_info o legal hi).1 (C.key_info o legal hi).2.1

theorem count_moves {J : Finset (Fin 6)} {M : Finset LegMove} (valid : ∀ i ∈ J, C.active i)
    (witness : ∀ i ∈ J, ∃ m ∈ M, Endpoints m.old (C.edge i).1 (C.edge i).2) : J.card ≤ M.card := by
  classical
  let target (i : Fin 6) := if h : i ∈ J then some (Classical.choose (witness i h)) else none
  have live {i : Fin 6} (h : i ∈ J) : target i = some (Classical.choose (witness i h)) := by
    simp only [target,dite_eq_left h]
  have bound : J.card ≤ (M.image some).card := by
    apply card_le_card_of_injOn target
    · intro i hi
      exact (live hi).symm ▸ mem_image_of_mem some (Classical.choose_spec (witness i hi)).1
    · intro i hi j hj eq
      rw [live hi,live hj] at eq
      obtain ⟨_,one⟩ := Classical.choose_spec (witness i hi)
      obtain ⟨_,two⟩ := Classical.choose_spec (witness j hj)
      apply C.edge_injective (valid i hi) (valid j hj)
      rw [Option.some.inj eq] at one
      exact Endpoints.common_edge one two
  exact bound.trans card_image_le

theorem key_clear {i : Fin 6} (hi : i ∈ C.keys o legal) (nonsplit : (C.cost o legal i).val≠2)
    (sub : E ⊆ H) (orient : Oriented H) (d : Subcubic H) (exposed : C.Exposed H) :
    ¬DoubleAligned H (C.edge i).1 (C.edge i).2 := by
  obtain ⟨a,t⟩ := C.nonaligned_spokes sub orient d exposed
  have rev {x y : ℕ} (h : ¬DoubleAligned H x y) : ¬DoubleAligned H y x := by
    rintro ⟨u,v,ne,one,two⟩
    have flip {w : ℕ} (k : Aligned H y x w) : Aligned H x y w := k.imp And.symm And.symm
    exact h ⟨u,v,ne,flip one,flip two⟩
  have atSpoke := (C.key_info o legal hi).2.2 nonsplit
  fin_cases i
  · exact a _ (Or.inl rfl) _ (Or.inl rfl)
  · exact rev (a _ (Or.inr rfl) _ (Or.inl rfl))
  · exact a _ (Or.inl rfl) _ (Or.inr rfl)
  · exact rev (a _ (Or.inr rfl) _ (Or.inr rfl))
  · have long := atSpoke.resolve_left (by decide)
    simpa [edge,long] using t long C.x (Or.inl rfl)
  · have long := atSpoke.resolve_left (by decide)
    exact rev (t long C.y (Or.inr rfl))

theorem size_keys (sub : E ⊆ F.graph) (girth : Girth5 G) (sep : NoSharedPentagon G) :
    2 ≤ (C.keys o legal).card ∧
      ((∀ m ∈ F.moves, m.old ∈ E → m.first=m.last) → 3 ≤ (C.keys o legal).card) := by
  let W := C.cost o legal
  have counts := C.cost_lower sub o legal girth sep
  change 2 ≤ (univ.filter (fun i : Fin 6 => Theta.countedAt C.long W i)).card ∧ _
  rw [Theta.count_function]
  refine ⟨counts.1,?_⟩
  intro single
  change 3 ≤ (univ.filter (fun i : Fin 6 => Theta.countedAt C.long W i)).card
  rw [Theta.count_function]
  apply counts.2
  have limit (i : Fin 6) (ai : C.active i) : (W i).val<2 := by
    have edge := C.edge_present i ai
    have eH := edge.mono sub
    by_contra! bad
    have two : (W i).val=2 := by have r := (W i).isLt; omega
    let p := C.edge i
    have width : 0 < (MoveFamily.vertices o legal p.1 p.2).length := by change 0<(W i).val; omega
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos width)
    obtain ⟨m,hm,atEdge,_,run⟩ := (MoveFamily.path_data o legal eH).2.2 a ha
    have arc : m.old ∈ F.graph := mem_union_right _ (mem_image_of_mem LegMove.old hm)
    have mE : m.old ∈ E := by
      rcases atEdge with eq | eq
      · rcases edge with e | e
        · exact eq.symm ▸ e
        · exact False.elim (legal _ _ (eq ▸ arc) (sub e))
      · rcases edge with e | e
        · exact False.elim (legal _ _ (sub e) (eq ▸ arc))
        · exact eq.symm ▸ e
    exact (run.1 two) (single _ hm mE)
  exact ⟨limit 0 (Or.inl (by decide)),limit 1 (Or.inl (by decide)),limit 2 (Or.inl (by decide)),
    limit 3 (Or.inl (by decide)),limit 4 (Or.inl (by decide)),fun long => limit 5 (Or.inr long)⟩

end CapFrame
end Seven
