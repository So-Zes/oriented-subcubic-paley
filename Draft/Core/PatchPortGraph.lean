module

public import Draft.Core.PatchFault
public import Draft.Core.DoubleQuery

@[expose] public section

/-!
# Graphs disclosed by a boundary strategy

The internal patch, the spokes and all previously disclosed directed
edges on the numbered ports are embedded together. Every short-cycle,
theta or degree witness in this graph rules out the corresponding branch.
-/

namespace Seven.PentagonUnion
open NamedQuery

variable {k m r : ℕ}

def withPorts (P : PortTemplate k m) (slot : Fin m → Fin r) (K : Finset (Fin r × Fin r)) :
    Finset (Fin (k+r) × Fin (k+r)) :=
  P.edges.image (Prod.map (Fin.castAdd r) (Fin.castAdd r)) ∪
  Finset.univ.image (fun j => ((P.spot j).castAdd r, Fin.natAdd k (slot j))) ∪
  K.image (Prod.map (Fin.natAdd k) (Fin.natAdd k))

theorem withPorts_copy {P : PortTemplate k m} {G : Finset (ℕ × ℕ)} {v : Fin k → ℕ} {p : Fin r → ℕ} {slot : Fin m → Fin r}
    (copy : TemplateCopy P.edges G v) (q : P.Chart G v (p ∘ slot)) (different : Function.Injective p) (outside : ∀ i j, v i ≠ p j)
    {K : Finset (Fin r × Fin r)} (seen : Seen G p K) : TemplateCopy (withPorts P slot K) G (Fin.append v p) := by
  refine ⟨Fin.append_injective_iff.2 ⟨copy.1,different,outside⟩,?_⟩
  intro e he
  rcases Finset.mem_union.1 he with old | new
  · rcases Finset.mem_union.1 old with inner | contact
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.1 inner
      simpa only [Prod.map_fst,Prod.map_snd,Fin.append_left] using copy.2 a ha
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.1 contact
      simpa only [Fin.append_left,Fin.append_right,Function.comp_apply] using q.contact j
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.1 new
    simp only [Prod.map_fst,Prod.map_snd,Fin.append_right]
    exact Or.inl (seen a ha)

inductive Reason (k m : ℕ) where
  | both (e : Fin m × Fin m)
  | fault (w : Fault (k+m))

def Reason.Fits (P : PortTemplate k m) (slot : Fin m → Fin r) (K : Finset (Fin r × Fin r)) : Reason k r → Prop
  | .both e => e ∈ K ∧ e.swap ∈ K
  | .fault w => w.Fits (withPorts P slot K)

instance (P : PortTemplate k m) (slot : Fin m → Fin r) (K : Finset (Fin r × Fin r)) (w : Reason k r) : Decidable (w.Fits P slot K) := by
  cases w <;> unfold Reason.Fits <;> infer_instance

theorem Reason.denies {P : PortTemplate k m} {G : Finset (ℕ × ℕ)} {v : Fin k → ℕ} {p : Fin r → ℕ} {slot : Fin m → Fin r}
    (copy : TemplateCopy P.edges G v) (q : P.Chart G v (p ∘ slot)) (inj : Function.Injective p) (outside : ∀ i j, v i ≠ p j)
    (graph : C4C G) (girth : Girth5 G) (theta : NoTheta G) {K : Finset (Fin r × Fin r)}
    (w : Reason k r) (cert : w.Fits P slot K) : ¬ Seen G p K := by
  intro seen
  cases w with
  | both e => exact graph.oriented _ _ (seen _ cert.1) (seen _ cert.2)
  | fault w => exact w.contra cert (withPorts_copy copy q inj outside seen) graph girth theta

end Seven.PentagonUnion
