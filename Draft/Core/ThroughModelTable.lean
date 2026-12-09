module

public import Draft.Core.ThroughWitnesses
public import Draft.Core.ThroughShapeRows0
public import Draft.Core.ThroughShapeRows1
public import Draft.Core.ThroughShapeRows2
public import Draft.Core.ThroughShapeRows3
public import Draft.Core.ThroughShapeRows4
public import Draft.Core.ThroughShapeRows5
public import Draft.Core.ThroughShapeRows6

@[expose] public section

namespace Seven.Through.Frame
open PairTable

theorem all_models {l : List Edge} (shape : Shape l) (ms : List Edge) (sub : ms.Sublist (canonical l))
    (size : ms.length ≤ 3) (nd : (ends ms).Nodup) (ns : List (Fin 6)) (pn : ns.Nodup) (len : ns.length = (ends ms).length) :
    ¬ Girth5 (frame (canonical l) ms ns).toFinset ∨ ¬ NoSharedPentagon (frame (canonical l) ms ns).toFinset := by
  have mem := listed shape
  simp only [forms,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · rw [h0] at sub ⊢
    exact shape0_sound keys_sound _ sub size nd _ pn len
  · rw [h1] at sub ⊢
    exact shape1_sound keys_sound _ sub size nd _ pn len
  · rw [h2] at sub ⊢
    exact shape2_sound keys_sound _ sub size nd _ pn len
  · rw [h3] at sub ⊢
    exact shape3_sound keys_sound _ sub size nd _ pn len
  · rw [h4] at sub ⊢
    exact shape4_sound keys_sound _ sub size nd _ pn len
  · rw [h5] at sub ⊢
    exact shape5_sound keys_sound _ sub size nd _ pn len
  · rw [h6] at sub ⊢
    exact shape6_sound keys_sound _ sub size nd _ pn len

end Seven.Through.Frame
