module

public import Draft.Core.ModelMarks
public import Draft.Core.SmallModels

@[expose] public section

/-!
# Marks on a single end of a chain

The nine oriented end models comprise one diamond and a square with its
other pair closed by an arc or a two-edge path. When at most two edges
are subdivided, 120 placements retain a short cycle and the other 48
have two pentagons sharing an edge. The witnesses come from
`scripts/core/end_cap_marks.py`.
-/

namespace Seven.ChainEnds.Cap
open PairTable RunTable MarkTable

/-- The end with two triangles. -/
def gamma : List Edge := [(2,0),(2,1),(0,3),(1,3),(2,3)]

/-- A square, including its remote closing. -/
def quad (back flip long : Bool) : List Edge :=
  (if back then [(2,0),(3,0),(2,1),(3,1)] else [(0,2),(0,3),(1,2),(1,3)]) ++
    closing 0 1 4 flip long

inductive Model : List Edge → Prop
  | diamond : Model gamma
  | square (s r l : Bool) : Model (quad s r l)

private theorem quad_arcs (g : Fin 8 → ℕ) (s r l : Bool) :
    arcsOf g (quad (!s) r l) = Seven.square s (g 0) (g 1) (g 2) (g 3) ∪
      (closing (g 0) (g 1) (g 4) r l).toFinset := by
  rw [quad, arcs_append, arcs_closing]
  cases s <;> simp [arcsOf, Seven.square]

theorem model_of_end {E : Finset (ℕ × ℕ)} {x y : ℕ} (h : EndPiece E x y) :
    ∃ l, Model l ∧ Copy l E := by
  cases h with
  | @diamond x y s t nd =>
    let g := names [x,y,s,t]
    refine ⟨gamma,.diamond,g,(names_injective nd).injOn,?_⟩
    have base : arcsOf g gamma = {(g 2,g 0),(g 2,g 1),(g 0,g 3),(g 1,g 3),(g 2,g 3)} := by
      simp [arcsOf, gamma]
    rw [base]
    rfl
  | @square dir C a b x y cl ab xy dx dy ha hb =>
    obtain ⟨z,r,l,eq,za,zb,loc⟩ := closing_data cl {x,y}
    have zx : x ≠ z := fun k => loc.elim (fun zC => dx (k ▸ zC)) (fun hz => hz (by simp [k]))
    have zy : y ≠ z := fun k => loc.elim (fun zC => dy (k ▸ zC)) (fun hz => hz (by simp [k]))
    have nd : [a,b,x,y,z].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
        not_or,not_false_eq_true,and_true]
      exact ⟨⟨ab,fun e => dx (e ▸ ha),fun e => dy (e ▸ ha),za.symm⟩,
        ⟨fun e => dx (e ▸ hb),fun e => dy (e ▸ hb),zb.symm⟩,⟨xy,zx⟩,zy⟩
    refine ⟨_,.square (!dir) r l,names [a,b,x,y,z],(names_injective nd).injOn,?_⟩
    rw [quad_arcs,Finset.union_comm C,eq]
    rfl

def shortWitnesses : List ShortCircuit :=
  [.quad 0 2 1 3,
   .tri 0 1 2,
   .quad 0 1 2 8,
   .quad 0 2 1 4,
   .quad 0 3 1 4,
   .tri 0 1 3,
   .quad 0 2 1 9,
   .quad 0 3 1 9,
   .quad 0 1 3 8,
   .quad 0 1 8 2,
   .tri 0 2 3,
   .quad 0 3 2 8,
   .quad 0 2 3 8,
   .quad 0 2 9 3,
   .quad 1 2 9 3,
   .quad 0 2 3 9,
   .tri 1 2 3]

def pentagonWitnesses : List Fork :=
  [fork 0 2 3 8 1 4 9 1,
   fork 0 2 3 8 1 9 4 1,
   fork 0 2 4 9 1 8 3 1,
   fork 0 2 8 3 1 9 4 1,
   fork 0 3 2 8 1 4 9 1,
   fork 0 3 2 8 1 9 4 1,
   fork 0 3 4 9 1 8 2 1,
   fork 0 3 8 2 1 9 4 1,
   fork 0 4 2 8 1 3 9 1,
   fork 0 4 2 9 1 8 3 1,
   fork 0 4 3 9 1 8 2 1,
   fork 0 4 8 2 1 9 3 1]

def checkCase (l ms : List Edge) : Bool :=
  let m := liftMask (MarkTable.expand l ms)
  shortWitnesses.any (fun w => w.fits m) || pentagonWitnesses.any (fun w => w.fits m)

def check (l : List Edge) : Bool :=
  (List.range 3).all fun k => (l.sublistsLen k).all (checkCase l)

private theorem model_check {l : List Edge} (h : Model l) : l.Nodup ∧ check l = true := by
  have d : gamma.Nodup ∧ check gamma = true := by decide +kernel
  have q : ∀ s r k, (quad s r k).Nodup ∧ check (quad s r k) = true := by decide +kernel
  cases h with
  | diamond => exact d
  | square s r k => exact q s r k

/-- Each individual end uses at least three of the actual marked edges. -/
theorem three_marks {E G M : Finset (ℕ × ℕ)} {x y : ℕ} {z : (ℕ × ℕ) → ℕ}
    (h : EndPiece E x y) (marks : MarkedCopy E G M z) (girth : Girth5 G)
    (sep : NoSharedPentagon G) : 3 ≤ M.card := by
  obtain ⟨l,model,copy⟩ := model_of_end h
  obtain ⟨nd,cert⟩ := model_check model
  apply model_mark_bound nd _ copy marks girth sep
  intro ms sub few
  have hlen := List.all_eq_true.1 cert ms.length (List.mem_range.2 few)
  have ok := List.all_eq_true.1 hlen ms (List.mem_sublistsLen_self sub)
  simp only [checkCase,Bool.or_eq_true,List.any_eq_true] at ok
  exact Or.inr (ok.elim (fun ⟨w,_,yes⟩ => Or.inl (w.not_girth yes))
    (fun ⟨w,_,yes⟩ => Or.inr (w.conflict yes)))

theorem six_marks {S G M : Finset (ℕ × ℕ)} {z : (ℕ × ℕ) → ℕ}
    (h : TwoPieces S) (marks : MarkedCopy S G M z) (girth : Girth5 G)
    (sep : NoSharedPentagon G) : 6 ≤ M.card := by
  obtain ⟨A,i,B,j,away,⟨_,_,a⟩,_,_,b⟩ := h
  have ab : Disjoint (A ∩ M) (B ∩ M) := Finset.disjoint_left.2 fun _ x y =>
    Finset.disjoint_left.1 away (fst_mem_supp (Finset.mem_inter.1 x).1)
      (fst_mem_supp (Finset.mem_inter.1 y).1)
  have u := three_marks a (marks.restrict i) girth sep
  have v := three_marks b (marks.restrict j) girth sep
  have both := Finset.card_le_card
    (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right : (A ∩ M) ∪ (B ∩ M) ⊆ M)
  rw [Finset.card_union_of_disjoint ab] at both
  omega

end Seven.ChainEnds.Cap
