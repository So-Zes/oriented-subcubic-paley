module

public import Draft.Core.ThetaChart
public import Draft.Core.ThetaBackupMasks
public import Draft.Core.EndRobust

@[expose] public section

/-!
# Complete five-port reduction for Lemma 7.1

Read the actual signs on the three limbs, realize their certified
one-arc request strategy and use the resulting exterior labels to fill
all seven named vertices of the theta.
-/

namespace Seven.Theta
open FiveMasks NamedQuery

private theorem denied {G : Finset (ℕ × ℕ)} {v : Fin 7 → ℕ} {p : Fin 5 → ℕ}
    (q : five.Chart G v p) (copy : TemplateCopy five.edges G v) (girth : Girth5 G)
    (i j : Fin 5) (b : ban i j = true) : (p i,p j) ∉ G := by
  have first : Nb G (v 3) (v 4) := copy.nb (by decide +kernel)
  have last : Nb G (v 5) (v 6) := copy.nb (by decide +kernel)
  have f := (girth.consecutive_ports first (q.contact 1) (q.contact 2)
    (q.patch.outer 3 2).symm (q.patch.outer 4 1).symm).2
  have l := (girth.consecutive_ports last (q.contact 3) (q.contact 4)
    (q.patch.outer 5 4).symm (q.patch.outer 6 3).symm).2
  rcases of_decide_eq_true b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact fun edge => f (Or.inl edge)
  · exact fun edge => f (Or.inr edge)
  · exact fun edge => l (Or.inl edge)
  · exact fun edge => l (Or.inr edge)

private theorem pack3 : ∀ x y z : Bool, ∃ s : Fin 8,
    s.val.testBit 0 = x ∧ s.val.testBit 1 = y ∧ s.val.testBit 2 = z := by decide +kernel
private theorem pack5 : ∀ x y z a b : Bool, ∃ s : Fin 32,
    s.val.testBit 0 = x ∧ s.val.testBit 1 = y ∧ s.val.testBit 2 = z ∧
    s.val.testBit 3 = a ∧ s.val.testBit 4 = b := by decide +kernel

/-- A boundary plan valid with distinct names. A one-pair plan also works
with repeated names. The other plans carry one backup for each possible diagonal. -/
def NamedRows : Prop :=
  ∀ (s : Fin 8) (t u : Fin 32), ∃ plan : List (Query (Fin 5)),
    Playable (fun i j => ban i j = true) 7 ∅ plan ∧
      (∀ b : Boundary, spectrum plan b → ∃ a, Fits s t u a b) ∧
      (plan.all (onePair apart) = true ∨ Backup s t u 1 4 ∧ Backup s t u 2 3)

variable (rows : NamedRows)
include rows

private theorem exterior {n G} (h : CoreFailure n G) (sTheorem : Stmt.ObstructionTheorem)
    (tips : ObstructionTipSquare) (girth : Girth5 G) {v : Fin 7 → ℕ} {p : Fin 5 → ℕ}
    (copy : TemplateCopy five.edges G v) (q : five.Chart G v p) (s : Fin 8) (t u : Fin 32) :
    ∃ f, QMap (del G (range v)) f ∧ ∃ a, Fits s t u a (f ∘ p) := by
  obtain ⟨plan,play,finish,possibilities⟩ := rows s t u
  have different (i j : Fin 5) (ok : apart i j = true) : p i ≠ p j := by
    obtain ⟨ij,diag⟩ := of_decide_eq_true ok
    exact five_apart q copy girth ij diag
  have run (plan : List (Query (Fin 5))) (legal : Playable (fun i j => ban i j = true) 7 ∅ plan)
      (simple : plan.all (onePair apart) = true) :
      ∃ f, QMap (del G (range v)) f ∧ spectrum plan (f ∘ p) :=
    realize_one_pair_plan h sTheorem girth ⟨v 0,mem_range.2 ⟨0,rfl⟩⟩ q.subset p q.outerAt
      (denied q copy girth) apart different plan (by simpa only [q.size] using legal) simple
  rcases possibilities with single | alternatives
  · obtain ⟨f,hf,good⟩ := run plan play single
    exact ⟨f,hf,finish _ good⟩
  · rcases five_collision q copy girth with inj | eq | eq
    · have win := play.wins (endOK := fun b => ∃ a, Fits s t u a b)
        (fun _ _ good => finish _ good)
      apply realize_tree (finish := fun b => ∃ a, Fits s t u a b) h sTheorem tips short_after_erase girth q.subset p inj q.outerAt
        (denied q copy girth) plan
      simpa only [q.size] using win
    · obtain ⟨moves,leg,simple,finish⟩ := alternatives.1
      obtain ⟨f,hf,good⟩ := run moves leg simple
      exact ⟨f,hf,finish (f ∘ p) (congrArg f eq) good⟩
    · obtain ⟨moves,leg,simple,finish⟩ := alternatives.2
      obtain ⟨f,hf,good⟩ := run moves leg simple
      exact ⟨f,hf,finish (f ∘ p) (congrArg f eq) good⟩

theorem of_five_ports {n G} (h : CoreFailure n G) (sTheorem : Stmt.ObstructionTheorem)
    (tips : ObstructionTipSquare) (girth : Girth5 G) {v : Fin 7 → ℕ} {p : Fin 5 → ℕ}
    (copy : TemplateCopy five.edges G v) (q : five.Chart G v p) : Maps G := by
  obtain ⟨s,s₀,s₁,s₂⟩ := pack3 (dir G (v 0) (v 2)) (dir G (v 2) (v 1)) (dir G (v 2) (p 0))
  obtain ⟨t,t₀,t₁,t₂,t₃,t₄⟩ := pack5 (dir G (v 0) (v 3)) (dir G (v 3) (v 4))
    (dir G (v 4) (v 1)) (dir G (v 3) (p 1)) (dir G (v 4) (p 2))
  obtain ⟨u,u₀,u₁,u₂,u₃,u₄⟩ := pack5 (dir G (v 0) (v 5)) (dir G (v 5) (v 6))
    (dir G (v 6) (v 1)) (dir G (v 5) (p 3)) (dir G (v 6) (p 4))
  obtain ⟨f,hf,a,fit⟩ := exterior rows h sTheorem tips girth copy q s t u
  simp only [Fits,s₀,s₁,s₂,t₀,t₁,t₂,t₃,t₄,u₀,u₁,u₂,u₃,u₄,Function.comp_apply] at fit
  obtain ⟨a0,a1,a2,b0,b1,b2,b3,b4,c0,c1,c2,c3,c4⟩ := fit
  apply q.patch.maps_dir h.graph.oriented hf Finset.Subset.rfl a
  · intro e he
    change e ∈ [(0,2),(2,1),(0,3),(3,4),(4,1),(0,5),(5,6),(6,1)] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.1 he
    fin_cases j <;> assumption

theorem no_theta_of_rows {n G} (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (tips : ObstructionTipSquare) (girth : Girth5 G) (v : Fin 7 → ℕ) : ¬ TemplateCopy five.edges G v := by
  intro copy
  obtain ⟨p,q⟩ := PortTemplate.exists_chart five_valid h.graph girth copy
  exact h.bad (of_five_ports rows h theoremS tips girth copy q)

end Seven.Theta
