module

public import Draft.Core.TreeWords
public import Draft.Core.FourFrames
public import Draft.Core.PuncturedArms

@[expose] public section

/-!
# The common bounded exception for tree and double-arc surgeries

In a tree replacement one removes the two adjacent centres, which have
no common neighbour. In a matching replacement one erases the two
disjoint requested arcs. Both operations are made on a cubic completion
of an elementary closure or a direct pair of end caps.
-/

namespace Seven
open SquareMasks SquareChain

inductive Carved {V : Type*} [DecidableEq V] (J B : Finset (V × V)) : Prop
  | tree {z w : V} (edge : (z,w) ∈ J) (noc : ∀ v, Nb J z v → ¬ Nb J w v)
      (outside : B=del J {z,w})
  | arcs {e f : V × V} (left : e ∈ J) (right : f ∈ J) (apart : PairTable.Apart e f)
      (six : 6 ≤ (supp J).card) (outside : B=(J.erase e).erase f)

def FiniteFourPole (B : Finset (ℕ × ℕ)) : Prop :=
  ∃ J, BoundedTreeCompletion J ∧ Oriented J ∧ (∀ v ∈ supp J, deg J v=3) ∧ Carved J B

theorem EdgeClosure.clear {G J : Finset (ℕ × ℕ)} {X : Finset ℕ} {z w : ℕ} (m : EdgeClosure G J (supp G \ X) z w)
    (sub : X ⊆ supp G) : del G X = del J {z,w} := by
  have equiv (v : ℕ) (hv : v ∈ supp J) : v ∉ ({z,w} : Finset ℕ) ↔ v ∈ supp G \ X := by
    constructor
    · intro away
      rw [m.support,Finset.mem_insert,Finset.mem_insert] at hv
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at away
      exact (hv.resolve_left away.1).resolve_left away.2
    · intro old
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨fun e => m.fresh_z (e ▸ old),fun e => m.fresh_w (e ▸ old)⟩
  have keep : del J {z,w} = inside J (supp G \ X) := by
    ext e
    simp only [mem_del,mem_inside]
    constructor
    · rintro ⟨he,a,b⟩
      exact ⟨he,(equiv _ (fst_mem_supp he)).1 a,(equiv _ (snd_mem_supp he)).1 b⟩
    · rintro ⟨he,a,b⟩
      exact ⟨he,(equiv _ (fst_mem_supp he)).2 a,(equiv _ (snd_mem_supp he)).2 b⟩
  rw [keep,m.old_arcs,inside_eq_del,Finset.sdiff_sdiff_eq_self sub]

theorem DoublePatch.carved {G X} (P : DoublePatch G X) (o : Fin 32)
    (m : EdgeClosure G (P.tree o) (supp G \ X) P.z P.w) (sub : X ⊆ supp G) :
    Carved (P.tree o) (del G X) := by
  have ⟨zstar,wstar⟩ := P.tree_stars o m
  have noCommon (v : ℕ) (zv : Nb (P.tree o) P.z v) (wv : Nb (P.tree o) P.w v) : False := by
    have notZ : v ≠ P.z := fun e => m.oriented.not_nb_self (e ▸ zv)
    have notW : v ≠ P.w := fun e => m.oriented.not_nb_self (e ▸ wv)
    have first := (zstar.nb v).1 zv
    have second := (wstar.nb v).1 wv
    have x0 : P.ends 0 ≠ P.ends 2 := P.ends.injective.ne (by decide +kernel)
    have x1 : P.ends 0 ≠ P.ends 3 := P.ends.injective.ne (by decide +kernel)
    have x2 : P.ends 1 ≠ P.ends 2 := P.ends.injective.ne (by decide +kernel)
    have x3 : P.ends 1 ≠ P.ends 3 := P.ends.injective.ne (by decide +kernel)
    grind
  rcases m.centre with edge | edge
  · exact .tree edge noCommon (m.clear sub)
  · exact .tree edge (fun v wv zv => noCommon v zv wv) (by rw [Finset.pair_comm P.w P.z]; exact m.clear sub)

theorem FourFrame.tree_case {n G X t} (m : FourFrame G X t) (failure : CoreFailure n G)
    (smaller : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap) (bound : ObstructionAttachment)
    (pivot : BetaPivot) {i j k l : Fin 4} (distinct : [i,j,k,l].Nodup) (o : Fin 32) :
    (∃ f, QMap (del G X) f ∧ (Strategy.tree i j k l o).Realizes (f ∘ t)) ∨
      FourFrame.HasWord (del G X) t ∨ FiniteFourPole (del G X) := by
  let π := FourFrame.perm distinct
  obtain ⟨P,eq⟩ := exists_doublePatch (π.toEmbedding.trans t) (fun v => m.outer (π v))
  have closure := P.tree_closure o failure.graph m.subset (by have := m.large; omega) m.room m.four
  rcases P.tree_families o failure smaller sound bound pivot m.subset m.large m.room m.four with
    ⟨f,map⟩ | finite | ⟨r,word⟩
  · have read := P.tree_read o map
    rw [eq] at read
    exact Or.inl ⟨f,read⟩
  · exact Or.inr (Or.inr ⟨_,finite,closure.oriented,closure.cubic,P.carved o closure m.subset⟩)
  · let rot := FourFrame.perm (i:=2) (j:=3) (k:=0) (l:=1) (by decide +kernel)
    rw [eq] at word
    exact Or.inr (Or.inl ⟨r,rot.trans π,word⟩)

theorem closed_puncture {n G X B J} {e f : ℕ × ℕ} (h : CoreFailure n G)
    (smaller : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap)
    (sub : X ⊆ supp G) (large : 2 ≤ X.card) (old : supp J ⊆ supp G \ X)
    (inc : J ⊆ del G X ∪ {e,f}) (closed : ClosedCompletion J) (ori : Oriented J)
    (cubic : ∀ v ∈ supp J, deg J v=3) (cut : Carved J B) : Maps G ∨ FiniteFourPole B := by
  have finish {S : Finset (ℕ × ℕ)} (part : S ⊆ J) (bad : Obstruction S) :
      Maps G ∨ (∃ l, PairTable.Shape l ∧ PairTable.Copy l S) ∨ ShortPair S := by
    rcases obstruction_parts bad with small | pair
    · exact Or.inr (Or.inl small)
    · exact (pair.maps_or_short h smaller sound sub large ((supp_mono part).trans old) (part.trans inc)).imp_right Or.inr
  rcases closed with plain | ⟨S,a,bad,missing,eq,_⟩
  · rcases finish Finset.Subset.rfl plain with good | small
    · exact Or.inl good
    · exact Or.inr ⟨J,⟨J,small,Or.inl rfl⟩,ori,cubic,cut⟩
  · have inside : S ⊆ J := eq ▸ Finset.subset_insert ..
    rcases finish inside bad with good | small
    · exact Or.inl good
    · exact Or.inr ⟨J,⟨S,small,Or.inr ⟨a,missing,eq⟩⟩,ori,cubic,cut⟩

end Seven
