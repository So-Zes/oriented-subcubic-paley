module

public import Draft.Core.LinkedPorts
public import Draft.Core.SquareChart

@[expose] public section

/-!
# A square enlarged across a reversed request

The two old boundary vertices become part of the patch. Their neighbours
on the enlarged boundary occupy the same two positions. A colouring of
the remaining graph extends whenever the six internal labels satisfy the
old square and the three added arcs.
-/

namespace Seven
open SquareMasks

namespace SquareGrow

def replace (b : Labels) (i j : Fin 4) (p q : Fin 7) : Labels :=
  fun k => if k = i then p else if k = j then q else b k

def Fits (o : Fin 256) (i j : Fin 4) (x y : Bool) (b : Labels) : Prop :=
  ∃ (p q : Fin 7) (a : Labels), paley q p ∧ incident x p (b i) ∧ incident y q (b j) ∧
    SquareMasks.Fits o.val a (replace b i j p q)

def shore (c s : Fin 4 ↪ ℕ) (i j : Fin 4) : Finset ℕ :=
  insert (s i) (insert (s j) (squareVertices c))

end SquareGrow

structure GrownSquare (G : Finset (ℕ × ℕ)) (c s t : Fin 4 ↪ ℕ) (o : Fin 256)
    (i j : Fin 4) (x y : Bool) : Prop where
  square : SquareChart G c s o
  reversed : (s j,s i) ∈ G
  outer : ∀ k, OuterAt G (SquareGrow.shore c s i j) (t k)
  left : Star G (s i) (c i) (s j) (t i)
  right : Star G (s j) (c j) (s i) (t j)
  fixed : ∀ k, k ≠ i → k ≠ j → t k = s k
  first : dir G (s i) (t i) = x
  second : dir G (s j) (t j) = y

namespace GrownSquare
open SquareGrow

variable {G : Finset (ℕ × ℕ)} {c s t : Fin 4 ↪ ℕ} {o : Fin 256} {i j : Fin 4} {x y : Bool}

theorem data (m : GrownSquare G c s t o i j x y) (h : C4C G) (order : 8 ≤ (supp G).card) :
    shore c s i j ⊆ supp G ∧ (shore c s i j).card = 6 ∧ (cut G (shore c s i j)).card = 4 := by
  have size : (squareVertices c).card = 4 := by simp [squareVertices]
  have four := h.square_cut (by omega) c m.square.edge
  obtain ⟨newSize,newCut⟩ := h.linked_ports_cut m.square.subset (by omega) (by omega) four
    (m.square.outer i) (m.square.outer j) (Or.inr m.reversed)
  exact ⟨Finset.insert_subset (right_mem_supp m.reversed) (Finset.insert_subset (left_mem_supp m.reversed)
    m.square.subset), newSize.trans (by omega),newCut⟩

theorem maps (m : GrownSquare G c s t o i j x y) (ori : Oriented G) {f : ℕ → Fin 7}
    (hf : QMap (del G (shore c s i j)) f) (hit : SquareGrow.Fits o i j x y (f ∘ t)) : Maps G := by
  obtain ⟨p,q,a,link,pi,qj,fit⟩ := hit
  have ji := ori.ne_of_nb (Or.inl m.reversed)
  have corner (k : Fin 4) : c k ∈ squareVertices c := Finset.mem_map.2 ⟨k,Finset.mem_univ _,rfl⟩
  have tj : t j ≠ s i := fun eq => (m.outer j).1 (eq ▸ Finset.mem_insert_self _ _)
  have leftMap : QMap (del G (insert (s j) (squareVertices c))) (Function.update f (s i) p) := by
    apply hf.extend (fun h => ori.ne_of_nb h rfl) p
    intro v sign outside edge
    rcases (m.left.nb v).1 edge.nb with rfl | rfl | rfl
    · exact (outside (Finset.mem_insert_of_mem (corner i))).elim
    · exact (outside (Finset.mem_insert_self _ _)).elim
    · simpa only [edge.eq_dir ori,m.first,Function.comp_apply] using pi
  let g := Function.update (Function.update f (s i) p) (s j) q
  have map : QMap (del G (squareVertices c)) g := by
    apply leftMap.extend (fun h => ori.ne_of_nb h rfl) q
    intro v sign outside edge
    rcases (m.right.nb v).1 edge.nb with rfl | rfl | rfl
    · exact (outside (corner j)).elim
    · have sTrue : sign = true := edge.unique ori (show SArc G true (s j) (s i) from m.reversed)
      simpa [sTrue] using link
    · simpa only [edge.eq_dir ori,m.second,Function.update_of_ne tj,Function.comp_apply] using qj
  have vals : g ∘ s = replace (f ∘ t) i j p q := by
    funext k
    by_cases ki : k = i
    · subst k
      simp [g,replace,ji.symm]
    by_cases kj : k = j
    · subst k
      simp [g,replace,ki]
    · simp [g,replace,ki,kj,s.injective.ne ki,s.injective.ne kj,m.fixed k ki kj]
  exact m.square.maps_fit ori map (vals ▸ fit)

end GrownSquare

theorem SquareChart.enlarge {G : Finset (ℕ × ℕ)} {c s : Fin 4 ↪ ℕ} {o : Fin 256}
    (m : SquareChart G c s o) (h : C4C G) (order : 9 ≤ (supp G).card) (i j : Fin 4)
    (reverse : (s j,s i) ∈ G) : ∃ (t : Fin 4 ↪ ℕ) (x y : Bool), GrownSquare G c s t o i j x y := by
  have size : (squareVertices c).card = 4 := by simp [squareVertices]
  obtain ⟨t,outer,left,right,fixed⟩ := h.expand_four_ports m.subset (by omega) (by omega)
    (h.square_cut (by omega) c m.edge) c s (fun k => Finset.mem_map.2 ⟨k,Finset.mem_univ _,rfl⟩)
    m.outside (fun k => ((m.stars k _).2 (Or.inr (Or.inr rfl))).symm) i j (Or.inr reverse)
  exact ⟨t,_,_,m,reverse,outer,left,right,fixed,rfl,rfl⟩

end Seven
