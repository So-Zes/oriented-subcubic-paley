module

public import Draft.Core.Requests

@[expose] public section

/-!
# Two disjoint port requests for the hexagon

With four distinct exterior ports the general request lemma yields either
one directed edge and one inequality, or two inequalities. Three deleted
sites suffice for both order bounds.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {X : Finset ℕ} {a b c d n : ℕ}

structure FourOuter (G : Finset (ℕ × ℕ)) (X : Finset ℕ) (a b c d : ℕ) : Prop where
  distinct : [a,b,c,d].Nodup
  first : OuterAt G X a
  second : OuterAt G X b
  third : OuterAt G X c
  fourth : OuterAt G X d

namespace FourOuter

private theorem matching (P : FourOuter G X a b c d) : SeparatePorts {(a,b),(c,d)} := by
  have nd := P.distinct
  simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,or_false,not_or,and_true] at nd
  intro x hx y hy ne
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (ne rfl)
  · simp [Finset.disjoint_left,portPair,nd.1.2.1,nd.1.2.2,nd.2.1.1,nd.2.1.2]
  · simp [Finset.disjoint_left,portPair,Ne.symm nd.1.2.1,Ne.symm nd.1.2.2,Ne.symm nd.2.1.1,Ne.symm nd.2.1.2]
  · exact False.elim (ne rfl)

private theorem valid (P : FourOuter G X a b c d) :
    ∀ e ∈ ({(a,b),(c,d)} : Finset (ℕ × ℕ)), e.1 ≠ e.2 ∧ ∀ x ∈ portPair e, OuterAt G X x := by
  intro e he
  have nd := P.distinct
  simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,or_false,not_or,and_true] at nd
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · refine ⟨nd.1.1,?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hit
    · exact P.first
    · exact (Finset.mem_singleton.1 hit).symm ▸ P.second
  · refine ⟨nd.2.2.1,?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hit
    · exact P.third
    · exact (Finset.mem_singleton.1 hit).symm ▸ P.fourth

theorem arc_inequality (P : FourOuter G X a b c d) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (inner : ObstructionTipSquare) (ends : ShortAfterErase)
    (girth : Girth5 G) (support : X ⊆ supp G) (size : 2 < X.card) (far : ¬ Nb G a b) :
    ∃ f, QMap (del G X) f ∧ paley (f a) (f b) ∧ f c ≠ f d := by
  have same : ({(a,b)} ∪ {(c,d)} : Finset (ℕ × ℕ)) = {(a,b),(c,d)} := by simp
  obtain ⟨f,old,ineq⟩ := failure.requests theoremS inner ends girth support {(a,b)} {(c,d)}
    (by simp) (by simpa using (show 1 < X.card by omega)) (same.symm ▸ P.matching)
    (fun e he => (P.valid _ (same ▸ he)).1) (fun e he => (P.valid _ (same ▸ he)).2) (by
      intro e he
      obtain rfl := Finset.mem_singleton.1 he
      exact fun arc => far (Nb.of_mem' arc))
  exact ⟨f,fun e h => old e (Finset.mem_union_left _ h),old (a,b) (by simp),ineq (c,d) (by simp)⟩

theorem inequalities (P : FourOuter G X a b c d) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (inner : ObstructionTipSquare) (ends : ShortAfterErase)
    (girth : Girth5 G) (support : X ⊆ supp G) (size : 2 < X.card) :
    ∃ f, QMap (del G X) f ∧ f a ≠ f b ∧ f c ≠ f d := by
  let R : Finset (ℕ × ℕ) := {(a,b),(c,d)}
  have hR : R.card ≤ 2 := by
    calc R.card ≤ ({(c,d)} : Finset (ℕ × ℕ)).card + 1 := Finset.card_insert_le ..
         _ = 2 := by simp
  have inR (e : ℕ × ℕ) (he : e ∈ ∅ ∪ R) : e ∈ R := by
    simpa only [Finset.empty_union] using he
  obtain ⟨f,old,ineq⟩ := failure.requests theoremS inner ends girth support ∅ R (by simp)
    (by omega) (by simpa using P.matching) (fun e he => (P.valid e (inR e he)).1)
    (fun e he => (P.valid e (inR e he)).2) (by simp)
  exact ⟨f,by simpa using old,ineq (a,b) (by simp [R]),ineq (c,d) (by simp [R])⟩

end FourOuter
end Seven
