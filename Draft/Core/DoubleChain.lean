module

public import Draft.Core.FourPoleRequests
public import Draft.Core.PinEffectiveness
public import Draft.Core.TipPeel

@[expose] public section

/-!
# The exceptional case for two inequality requests

If the double path replacement itself is an obstruction, delete one path
centre using the splitting theorem. The second path centre is an internal
vertex of the resulting forcing half with only two neighbours. Peeling
that vertex leaves exactly a word of squares on the old exterior.
-/

namespace Seven.DoublePatch
open SquareChain

variable {G : Finset (ℕ × ℕ)} {X : Finset ℕ} (P : DoublePatch G X)

theorem z_neighbours (v : ℕ) : Nb P.graph P.z v ↔ v = P.ends 0 ∨ v = P.ends 1 := by
  have noOld : ¬ Nb (del G X) P.z v := fun e => P.fresh_z (supp_mono del_subset e.left_mem)
  simp only [graph,first,nb_insert]
  simp [P.zw,Ne.symm (P.end_ne_z 0),Ne.symm (P.end_ne_z 1),
    Ne.symm (P.end_ne_z 2),Ne.symm (P.end_ne_z 3),noOld]

theorem w_neighbours (v : ℕ) : Nb P.graph P.w v ↔ v = P.ends 2 ∨ v = P.ends 3 := by
  have noOld : ¬ Nb P.first P.w v := fun e => P.w_not_first e.left_mem
  simp [graph,Ne.symm (P.end_ne_w 2),Ne.symm (P.end_ne_w 3),noOld]

theorem clear_centres : del (del P.graph {P.z}) {P.w} = del G X := by
  ext e
  constructor
  · intro he
    obtain ⟨hz,aw,bw⟩ := mem_del.1 he
    obtain ⟨arc,az,bz⟩ := mem_del.1 hz
    simp only [Finset.mem_singleton] at aw bw az bz
    simp only [graph,first,Finset.mem_insert] at arc
    rcases arc with rfl | rfl | rfl | rfl | old
    · exact (bw rfl).elim
    · exact (aw rfl).elim
    · exact (bz rfl).elim
    · exact (az rfl).elim
    · exact old
  · intro he
    have src := fst_mem_supp (del_subset he)
    have dst := snd_mem_supp (del_subset he)
    refine mem_del.2 ⟨mem_del.2 ⟨?_,?_,?_⟩,?_,?_⟩
    · simp [graph,first,he]
    · exact fun eq => P.fresh_z (Finset.mem_singleton.1 eq ▸ src)
    · exact fun eq => P.fresh_z (Finset.mem_singleton.1 eq ▸ dst)
    · exact fun eq => P.fresh_w (Finset.mem_singleton.1 eq ▸ src)
    · exact fun eq => P.fresh_w (Finset.mem_singleton.1 eq ▸ dst)

/-- Splitting at one of two degree-two sites and peeling the other gives
a word between the prescribed pairs, independently of all four signs. -/
theorem word_of_two_sites {S : Finset (ℕ × ℕ)} {z w a b c d : ℕ} (pivot : BetaPivot)
    (bad : Obstruction S) (ab : a ≠ b) (zw : z ≠ w) (wa : w ≠ a) (wb : w ≠ b) (cz : c ≠ z)
    (zN : ∀ v, Nb S z v ↔ v=a ∨ v=b) (wN : ∀ v, Nb S w v ↔ v=c ∨ v=d) :
    ∃ k, Word k (del (del S {z}) {w}) c d a b := by
  have present := ((zN _).2 (Or.inl rfl)).left_mem
  obtain force := pivot S bad z present a b ab fun v h => (zN v).1 h
  let A := del S {z}
  have first : Nb A w c := nb_del.2 ⟨(wN _).2 (Or.inl rfl),by simpa using zw.symm,by simpa using cz⟩
  have pair (v) (h : Nb A w v) : v=c ∨ v=d := (wN v).1 (nb_del.1 h).1
  have low : ¬Three A w := by
    rintro ⟨u,v,r,uv,ur,vr,wu,wv,wr⟩
    have hu := pair u wu
    have hv := pair v wv
    have hr := pair r wr
    grind
  obtain ⟨p,q,pq,wp,wq,k,word⟩ := (forcing_tip force w first.left_mem wa wb low).1 rfl
  rcases pair p wp with rfl | rfl <;> rcases pair q wq with rfl | rfl
  · exact (pq rfl).elim
  · exact ⟨k,word⟩
  · exact ⟨k,word.swapL⟩
  · exact (pq rfl).elim

theorem word_of_obstruction (pivot : BetaPivot) (bad : Obstruction P.graph) :
    ∃ k, Word k (del G X) (P.ends 2) (P.ends 3) (P.ends 0) (P.ends 1) := by
  obtain ⟨k,word⟩ := word_of_two_sites pivot bad (P.ends.injective.ne (by decide +kernel)) P.zw
    (P.end_ne_w 0).symm (P.end_ne_w 1).symm (P.end_ne_z 2) P.z_neighbours P.w_neighbours
  exact ⟨k,P.clear_centres ▸ word⟩

/-- The two requested inequalities can be realized unless the entire
exterior is a word between the two prescribed pairs. -/
theorem maps_or_word {n : ℕ} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (sound : Stmt.ObstructionNoMap) (pivot : BetaPivot) (sub : X ⊆ supp G)
    (large : 3 ≤ X.card) (room : X.card + 3 ≤ (supp G).card) (four : (cut G X).card = 4) :
    (∃ f, QMap (del G X) f ∧ f (P.ends 0) ≠ f (P.ends 1) ∧ f (P.ends 2) ≠ f (P.ends 3)) ∨
      ∃ k, Word k (del G X) (P.ends 2) (P.ends 3) (P.ends 0) (P.ends 1) :=
  (P.maps_or_obstruction h s sound sub large room four).imp_right (P.word_of_obstruction pivot)

end Seven.DoublePatch
