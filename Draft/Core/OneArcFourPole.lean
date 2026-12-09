module

public import Draft.Core.OneArcModels
public import Draft.Core.SmallModels
public import Draft.Core.ArcRequest
public import Draft.Parts.Arcs.Sparse

@[expose] public section

/-!
# A single directed arc between two ports of a four-pole

A long obstruction has two vertex-disjoint end pieces. Each one has too
many old arcs for an exterior shore. A single requested arc therefore
forces a short template, for which the only possibility is the missing
square arc of the six-vertex graph from Section 5.1(b).
-/

namespace Seven
namespace ChainEnds

variable {A : Finset (ℕ × ℕ)} {x y : ℕ}

private theorem end_density (base : Closing A x y) (xy : x ≠ y) :
    3 * (supp A).card ≤ 2 * A.card + 5 := by
  have path {u v z : ℕ} (uv : u ≠ v) (zu : z ≠ u) (zv : z ≠ v) :
      3 * (supp ({(u,z),(z,v)} : Finset (ℕ × ℕ))).card ≤
        2 * ({(u,z),(z,v)} : Finset (ℕ × ℕ)).card + 5 := by
    have support : supp ({(u,z),(z,v)} : Finset (ℕ × ℕ)) = {u,z,v} := by
      ext w
      simp only [supp_insert, supp_singleton, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [support]
    simp [uv, zu.symm, zv]
  rcases base with rfl | rfl | ⟨z, zx, zy, rfl | rfl⟩
  · simp [xy]
  · simp [xy.symm]
  · exact path xy zx zy
  · exact path xy.symm zy zx

theorem EndPiece.density (h : EndPiece A x y) :
    2 ≤ (supp A).card ∧ 3 * (supp A).card ≤ 2 * A.card + 3 := by
  cases h with
  | @diamond x y s t nodup =>
    have d : (x ≠ y ∧ x ≠ s ∧ x ≠ t) ∧ (y ≠ s ∧ y ≠ t) ∧ s ≠ t := by
      simpa [List.nodup_cons,not_or] using nodup
    obtain ⟨⟨xy,xs,xt⟩,⟨ys,yt⟩,st⟩ := d
    have sx := xs.symm
    have sy := ys.symm
    have tx := xt.symm
    have ty_ := yt.symm
    have ts := st.symm
    let D : Finset (ℕ × ℕ) := {(s,x),(s,y),(x,t),(y,t),(s,t)}
    have support : supp D = {x,y,s,t} := by
      ext v
      simp only [D, supp_insert, supp_singleton, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      tauto
    change 2 ≤ (supp D).card ∧ 3 * (supp D).card ≤ 2 * D.card + 3
    rw [support]
    simp [D, *]
  | @square dir C a b x y cl ab xy hx hy ha hb =>
    have vertex : supp (C ∪ Seven.square dir a b x y) = insert x (insert y (supp C)) := by
      ext u
      simp only [supp_union, Finset.mem_union, square_sites, Finset.mem_insert]
      constructor
      · rintro (old | rfl | rfl | rfl | rfl) <;> tauto
      · tauto
    have dis : Disjoint C (Seven.square dir a b x y) := by
      refine Finset.disjoint_left.2 fun e old added => ?_
      cases dir <;> simp only [Seven.square, Bool.false_eq_true, ite_false, ite_true,
        Finset.mem_insert, Finset.mem_singleton] at added <;>
        rcases added with rfl | rfl | rfl | rfl <;>
        first | exact hx (fst_mem_supp old) | exact hy (fst_mem_supp old) |
          exact hx (snd_mem_supp old) | exact hy (snd_mem_supp old)
    have four : (Seven.square dir a b x y).card = 4 := by
      cases dir <;> simp [Seven.square, *]
    have xnew : x ∉ insert y (supp C) := by simp [xy,hx]
    rw [vertex, Finset.card_union_of_disjoint dis, four, Finset.card_insert_of_notMem xnew,
      Finset.card_insert_of_notMem hy]
    have bound := end_density cl ab
    omega

theorem TwoPieces.not_one_arc {S G : Finset (ℕ × ℕ)} {X : Finset ℕ} {e : ℕ × ℕ}
    (long : TwoPieces S) (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (old : supp S ⊆ supp G \ X) (inPatch : S ⊆ insert e (del G X)) : False := by
  obtain ⟨E, i, F, j, dis, ⟨_, _, ep⟩, _, _, fp⟩ := long
  have uses {D : Finset (ℕ × ℕ)} {p q : ℕ} (piece : EndPiece D p q) (inc : D ⊆ S) : e ∈ D := by
    by_contra missing
    have orig : D ⊆ G := fun a ha =>
      del_subset ((Finset.mem_insert.1 (inPatch (inc ha))).resolve_left fun eq => missing (eq ▸ ha))
    obtain ⟨size, bound⟩ := piece.density
    have := h.exterior_density sub large ((supp_mono inc).trans old) size orig Finset.Subset.rfl
    omega
  exact Finset.disjoint_left.1 dis (fst_mem_supp (uses ep i)) (fst_mem_supp (uses fp j))

end ChainEnds

theorem C4C.one_arc_obstruction {G S : Finset (ℕ × ℕ)} {X : Finset ℕ} {e : ℕ × ℕ}
    (h : C4C G) (sound : Stmt.ObstructionNoMap) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (old : supp S ⊆ supp G \ X) (bad : Obstruction S) (inc : S ⊆ insert e (del G X)) :
    PairTable.BetaRim G X e := by
  have occurs : e ∈ S := by
    by_contra absent
    have kept : S ⊆ del G X := fun a ha =>
      (Finset.mem_insert.1 (inc ha)).resolve_left fun eq => absent (eq ▸ ha)
    exact sound S bad (Maps.mono kept (h.maps_del' sub (Finset.card_pos.1 (by omega))))
  rcases ChainEnds.obstruction_models bad with long | ⟨l,model,copy⟩
  · exact (long.not_one_arc h sub large old inc).elim
  · exact PairTable.copied_beta_rim h sub large old model copy inc occurs

theorem CoreFailure.fourPole_one_arc {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (sound : Stmt.ObstructionNoMap) {X : Finset ℕ} (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    {p q : ℕ} (hp : OuterAt G X p) (hq : OuterAt G X q) (ne : p ≠ q) :
    (∃ f, QMap (del G X) f ∧ paley (f p) (f q)) ∨ (q,p) ∈ G ∨ PairTable.BetaRim G X (p,q) := by
  classical
  by_cases reverse : (q,p) ∈ G
  · exact Or.inr (Or.inl reverse)
  have nonempty : X.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨o,d,size⟩ := legal_arc_request h.graph.oriented h.subcubic sub nonempty hp hq ne reverse
  by_cases good : Maps (insert (p,q) (del G X))
  · obtain ⟨f, map⟩ := good
    exact Or.inl ⟨f, map.mono (Finset.subset_insert ..), map.arc (Finset.mem_insert_self ..)⟩
  · obtain ⟨S, inc, bad⟩ := h.obstruction_smaller s o d size good
    have old := (supp_mono inc).trans (supp_insert_exterior hp.mem_exterior hq.mem_exterior)
    exact Or.inr (Or.inr (h.graph.one_arc_obstruction sound sub large old bad inc))

end Seven
