module

public import Draft.Core.SquareMasks

@[expose] public section

/-!
# The seven boundary relations of a chain of alternating squares

Each relation has 343 bits after translation of its first label to zero.
Two consecutive squares are joined by two oppositely directed edges.
After the third square the relation is independent of all previous signs.
-/

namespace Seven.SquareChain
open SquareMasks

def state (n : Fin 7) : ℕ := ![
  0x400000000000000020000000000010000008000000000000040000000002000000000001a3400d000000,
  0x4000000000200000000000001000000800000000000400000000000000020000000160058b00,
  0x4000404040406020200020203010100010101008080808080c0004040404040202020202035dbff3ffffff,
  0x4000404040406020200020203010100010101008080808080c000404040404020202020203ffff9ffb75ff,
  0x4040404040006020202000203010101010001808000808080c0400040404060202020002035dbff3ffffff,
  0x4040404040006020202000203010101010001808000808080c040004040406020202000203ffff9ffb75ff,
  0x4040404040406020202020203010101010101808080808080c040404040406020202020203ffffffffffff] n

def tail (link square : Bool) : ℕ :=
  if link then (if square then 0x7ac562c04c40316e20b16620161058b010100b0b2c7c5808040584162c0403162202026201010101010100
    else 0x464068d46be880a234682bb0118010111a3a28e880088f9d14144400054602020346801b010101010100)
  else (if square then 0x62c440404c6000202c20b171500017145cf8a808008a0a2c062c458016ee2b16222280eb010101010100
    else 0x4640404468c020346821a020101a3e34d0d008080d1a086804668d04768c02320346a35e01010101010100)

def has (m : ℕ) (a b c d : Fin 7) : Bool :=
  m.testBit (49*(b-a).val + 7*(c-a).val + (d-a).val)

theorem has_translate (m : ℕ) (a b c d k : Fin 7) :
    has m (a+k) (b+k) (c+k) (d+k) = has m a b c d := by simp [has]

def base (dir : Bool) : Fin 7 := if dir then 1 else 0

def next (n : Fin 7) (dir : Bool) : Fin 7 :=
  if n = 0 then (if dir then 3 else 2) else if n = 1 then (if dir then 5 else 4) else 6

private theorem base_bits : ∀ (s : Bool) (b c d : Fin 7),
    has (state (base s)) 0 b c d = true →
      incident s 0 c ∧ incident s 0 d ∧ incident s b c ∧ incident s b d := by decide +kernel

private theorem tail_bits : ∀ (s t : Bool) (b c d : Fin 7),
    has (tail s t) 0 b c d = true → ∃ u v : Fin 7,
      incident s 0 u ∧ incident (!s) b v ∧ incident t u c ∧ incident t u d ∧
      incident t v c ∧ incident t v d := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem step_bits : ∀ (n : Fin 7) (s t : Bool) (b c d : Fin 7),
    has (state (next n t)) 0 b c d = true → ∃ p q : Fin 7,
      has (state n) 0 b p q = true ∧ has (tail s t) p q c d = true := by decide +kernel

theorem base_edges {a b c d : Fin 7} {s : Bool} (h : has (state (base s)) a b c d = true) :
    incident s a c ∧ incident s a d ∧ incident s b c ∧ incident s b d := by
  rw [← has_translate _ a b c d (-a),add_neg_cancel] at h
  obtain ⟨ac,ad,bc,bd⟩ := base_bits s _ _ _ h
  exact ⟨by simpa [add_assoc] using (incident_translate s _ _ a).2 ac,
    by simpa [add_assoc] using (incident_translate s _ _ a).2 ad,
    by simpa [add_assoc] using (incident_translate s _ _ a).2 bc,
    by simpa [add_assoc] using (incident_translate s _ _ a).2 bd⟩

theorem tail_edges {a b c d : Fin 7} {s t : Bool} (h : has (tail s t) a b c d = true) :
    ∃ u v : Fin 7, incident s a u ∧ incident (!s) b v ∧ incident t u c ∧ incident t u d ∧
      incident t v c ∧ incident t v d := by
  rw [← has_translate _ a b c d (-a),add_neg_cancel] at h
  obtain ⟨u,v,au,bv,uc,ud,vc,vd⟩ := tail_bits s t _ _ _ h
  exact ⟨u+a,v+a,by simpa [add_assoc] using (incident_translate s _ _ a).2 au,
    by simpa [add_assoc] using (incident_translate (!s) _ _ a).2 bv,
    by simpa [add_assoc] using (incident_translate t _ _ a).2 uc,
    by simpa [add_assoc] using (incident_translate t _ _ a).2 ud,
    by simpa [add_assoc] using (incident_translate t _ _ a).2 vc,
    by simpa [add_assoc] using (incident_translate t _ _ a).2 vd⟩

theorem step {a b c d : Fin 7} (n : Fin 7) (s t : Bool)
    (h : has (state (next n t)) a b c d = true) :
    ∃ p q : Fin 7, has (state n) a b p q = true ∧ has (tail s t) p q c d = true := by
  rw [← has_translate _ a b c d (-a),add_neg_cancel] at h
  obtain ⟨p,q,old,new⟩ := step_bits n s t _ _ _ h
  refine ⟨p+a,q+a,?_,?_⟩
  · rw [← has_translate _ _ _ _ _ a] at old
    simpa [add_assoc] using old
  · rw [← has_translate _ _ _ _ _ a] at new
    simpa [add_assoc] using new

theorem swap_left : ∀ (n : Fin 7) (a b c d : Fin 7),
    has (state n) b a c d = has (state n) a b c d := by decide +kernel

theorem swap_right : ∀ (n : Fin 7) (a b c d : Fin 7),
    has (state n) a b d c = has (state n) a b c d := by decide +kernel

theorem next_large : ∀ (n : Fin 7) (s : Bool), 2 ≤ (next n s).val := by decide +kernel

theorem stable (s : Bool) : next 6 s = 6 := by cases s <;> rfl

end Seven.SquareChain
