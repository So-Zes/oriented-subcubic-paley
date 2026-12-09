module

public import Draft.Core.PentagonUnion

@[expose] public section

/-!
# Finite witnesses for impossible changes to a patch

A certificate names an actual short cycle, a theta, or four different
neighbours at one vertex. An injective occurrence in a cubic graph with
the established girth and theta exclusions would carry the same fault.
-/

namespace Seven.PentagonUnion

inductive Fault (k : ℕ) where
  | triangle (a b c : Fin k)
  | quadrangle (a b c d : Fin k)
  | theta (v : Fin 7 → Fin k)
  | degree (u a b c d : Fin k)

def Fault.Fits {k : ℕ} (f : Fault k) (E : Finset (Fin k × Fin k)) : Prop :=
  match f with
  | .triangle a b c => Nb E a b ∧ Nb E b c ∧ Nb E a c
  | .quadrangle a b c d => a ≠ c ∧ b ≠ d ∧ Nb E a b ∧ Nb E b c ∧ Nb E c d ∧ Nb E d a
  | .theta v => (∀ i j, v i = v j → i = j) ∧ ∀ e ∈ Theta.five.edges, Nb E (v e.1) (v e.2)
  | .degree u a b c d => [a,b,c,d].Nodup ∧ Nb E u a ∧ Nb E u b ∧ Nb E u c ∧ Nb E u d

instance {k : ℕ} (w : Fault k) (E : Finset (Fin k × Fin k)) : Decidable (w.Fits E) := by
  cases w <;> unfold Fault.Fits <;> infer_instance

theorem Fault.contra {k : ℕ} {G : Finset (ℕ × ℕ)} {v : Fin k → ℕ} {E : Finset (Fin k × Fin k)}
    (fault : Fault k) (good : fault.Fits E) (copy : TemplateCopy E G v)
    (graph : C4C G) (girth : Girth5 G) (noTheta : NoTheta G) : False := by
  cases fault with
  | triangle a b c => exact girth.three _ _ _ (copy.nb good.1) (copy.nb good.2.1) (copy.nb good.2.2)
  | quadrangle a b c d =>
    obtain ⟨ac,bd,ab,bc,cd,da⟩ := good
    exact girth.four _ _ _ _ (copy.1.ne ac) (copy.1.ne bd) (copy.nb ab) (copy.nb bc) (copy.nb cd) (copy.nb da)
  | theta g =>
    apply noTheta (v ∘ g)
    exact ⟨fun {_ _} h => good.1 _ _ (copy.1 h),fun e he => copy.nb (good.2 e he)⟩
  | degree u a b c d =>
    obtain ⟨nd,ua,ub,uc,ud⟩ := good
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    have star := star_of_three graph.oriented (graph.cubic _ (copy.nb ua).left_mem).le
      (copy.1.ne (by grind : a ≠ b)) (copy.1.ne (by grind : a ≠ c)) (copy.1.ne (by grind : b ≠ c))
      (copy.nb ua) (copy.nb ub) (copy.nb uc)
    rcases (star.nb _).1 (copy.nb ud) with eq | eq | eq <;> have := copy.1 eq <;> grind

theorem induced_of_fault {k : ℕ} {E : Finset (Fin k × Fin k)} {G : Finset (ℕ × ℕ)} {v : Fin k → ℕ}
    (copy : TemplateCopy E G v) (graph : C4C G) (girth : Girth5 G) (none : NoTheta G)
    (test : ∀ i j, Nb E i j ∨ ∃ w : Fault k, w.Fits (insert (i,j) E)) {i j : Fin k}
    (actual : Nb G (v i) (v j)) : Nb E i j := by
  rcases test i j with edge | ⟨w,ok⟩
  · exact edge
  · apply False.elim
    apply w.contra ok (v := v) _ graph girth none
    refine ⟨copy.1,?_⟩
    intro e he
    rcases Finset.mem_insert.1 he with rfl | old
    · exact actual
    · exact copy.2 e old

def touch {k : ℕ} (E : Finset (Fin k × Fin k)) (a b : Fin k) : Finset (Fin (k+1) × Fin (k+1)) :=
  insert (a.castSucc,Fin.last k) (insert (b.castSucc,Fin.last k) (E.image (Prod.map Fin.castSucc Fin.castSucc)))

theorem touch_copy {k : ℕ} {E : Finset (Fin k × Fin k)} {G : Finset (ℕ × ℕ)} {v : Fin k → ℕ}
    (copy : TemplateCopy E G v) {z : ℕ} (out : ∀ i, z ≠ v i) {a b : Fin k}
    (az : Nb G (v a) z) (bz : Nb G (v b) z) : TemplateCopy (touch E a b) G (Fin.snoc v z) := by
  refine ⟨Fin.snoc_injective_iff.2 ⟨copy.1,fun ⟨i,eq⟩ => out i eq.symm⟩,?_⟩
  intro e he
  rcases Finset.mem_insert.1 he with rfl | tail
  · simpa using az
  rcases Finset.mem_insert.1 tail with rfl | old
  · simpa using bz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.1 old
  simpa only [Prod.map_fst,Prod.map_snd,Fin.snoc_castSucc] using copy.2 p hp

theorem contact_of_fault {k m} {P : PortTemplate k m} {G : Finset (ℕ × ℕ)} {v : Fin k → ℕ} {p : Fin m → ℕ}
    (copy : TemplateCopy P.edges G v) (q : P.Chart G v p) (graph : C4C G) (girth : Girth5 G)
    (none : NoTheta G) {i j : Fin m} {w : Fault (k+1)}
    (bad : w.Fits (touch P.edges (P.spot i) (P.spot j))) : p i ≠ p j := by
  intro eq
  exact w.contra bad (touch_copy copy (fun a => q.patch.outer a i) (q.contact i)
    (eq.symm ▸ q.contact j)) graph girth none

end Seven.PentagonUnion
