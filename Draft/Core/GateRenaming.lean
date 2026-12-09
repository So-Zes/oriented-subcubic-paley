module

public import Draft.Core.GatePatch
public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# Transporting a numbered gate table to a physical placement

Only the central vertex labels must be given independent names. Exterior
labels may coincide, provided the named exterior contacts remain outside
the central set. Directed and inequality requests pull back through the
same map.
-/

namespace Seven

open Finset

namespace GatePiece

def rename (φ : ℕ → ℕ) : GatePiece → GatePiece
  | .direct a b => .direct (φ a) (φ b)
  | .tip z w s => .tip (φ z) (φ w) s
  | .mark q a r w s => .mark (φ q) (φ a) (φ r) (φ w) s
  | .run q a b r u v => .run (φ q) (φ a) (φ b) (φ r) (φ u) (φ v)

def labels : GatePiece → Finset ℕ
  | .direct u v | .tip u v _ => {u,v}
  | .mark q _ r w _ => {q,r,w}
  | .run q _ _ r u v => {q,r,u,v}

theorem fits_rename (p : GatePiece) (φ : ℕ → ℕ) (f : ℕ → Fin 7) :
    (p.rename φ).Fits f ↔ p.Fits (f ∘ φ) := by cases p <;> rfl

theorem fits_congr {f g : ℕ → Fin 7} (p : GatePiece) (same : ∀ v ∈ p.labels, f v = g v) :
    p.Fits f ↔ p.Fits g := by
  cases p with
  | direct u v =>
    simp only [Fits,same u (by simp [labels]),same v (by simp [labels])]
  | tip z w s =>
    simp only [Fits,same z (by simp [labels]),same w (by simp [labels])]
  | mark q a r w s =>
    simp only [Fits,same q (by simp [labels]),same r (by simp [labels]),same w (by simp [labels])]
  | run q a b r u v =>
    simp only [Fits,same q (by simp [labels]),same r (by simp [labels]),same u (by simp [labels]),
      same v (by simp [labels])]

end GatePiece

namespace GateShape

def rename (T : GateShape) (φ : ℕ → ℕ) : GateShape :=
  ⟨T.core.image φ,T.pieces.image (GatePiece.rename φ)⟩

theorem Certificate.rename {T : GateShape} {D R : ArcPin.ArcSet} (cert : T.Certificate D R)
    (φ : ℕ → ℕ) (central : Set.InjOn φ ↑T.core)
    (separate : ∀ p ∈ T.pieces, ∀ v ∈ p.labels, v ∉ T.core → φ v ∉ T.core.image φ) :
    (T.rename φ).Certificate (ren φ D) (ren φ R) := by
  classical
  intro f directed unequal
  have direct : QMap D (f ∘ φ) := fun e he => directed _ (map_mem_ren he)
  have ne : ∀ e ∈ R, (f ∘ φ) e.1 ≠ (f ∘ φ) e.2 := fun e he => unequal _ (map_mem_ren he)
  obtain ⟨c,fits⟩ := cert (f ∘ φ) direct ne
  let names (i : T.core) := φ i
  have inj : Function.Injective names := fun i j eq => Subtype.ext (central i.property j.property eq)
  let g := Function.extend names (fun i : T.core => c i) (fun _ => 0)
  have atCore (i : T.core) : g (φ i) = c i := inj.extend_apply ..
  refine ⟨g,?_⟩
  intro piece inImage
  obtain ⟨p,member,rfl⟩ := mem_image.1 inImage
  apply (p.fits_rename φ _).2
  apply (p.fits_congr _).1 (fits p member)
  intro v hv
  change (if v ∈ T.core then c v else f (φ v)) =
    (if φ v ∈ T.core.image φ then g (φ v) else f (φ v))
  by_cases centralV : v ∈ T.core
  · rw [ite_eq_left centralV,ite_eq_left (mem_image_of_mem φ centralV)]
    exact (atCore ⟨v,centralV⟩).symm
  · simp only [ite_eq_right centralV,ite_eq_right (separate p member v hv centralV)]

end GateShape
end Seven
