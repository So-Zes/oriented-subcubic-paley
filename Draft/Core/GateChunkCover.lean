module

public import Draft.Core.GateBitRules
public import Draft.Core.GateChunkRead
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Converting a complete numerical block row to the printed gate rules -/

namespace Seven.GateBits

open GateTable

private theorem base_at (cs : List Cell) (j i : ℕ) (hi : i < cs.length) :
    (bases none j cs)[i]'(by simpa using hi)=cs[i].kind.base (j+i) := by
  induction cs generalizing i j with
  | nil => simp at hi
  | cons h t ih =>
    cases i with
    | zero => simpa [bases] using h.base_none j
    | succ i =>
      simpa only [bases,List.getElem_cons_succ,show j+1+i=j+(i+1) by omega] using
        ih (j+1) i (by simpa using hi)

theorem bases_radices (cs : List Cell) : bases none 0 cs=radices (cs.map Cell.kind) := by
  apply List.ext_getElem (by simp [radices])
  intro i h _
  have hi : i < cs.length := by simpa using h
  rw [base_at cs 0 i hi]
  simp [radices]

private theorem index_as_enc (O : Outside) (cs : List Cell) (j : ℕ) (d : ℕ → ℕ)
    (correct : ∀ i (hi : i < cs.length), d i=cs[i].kind.digit O (j+i)) :
    index none O j cs=Slice.enc (bases none j cs) d := by
  induction cs generalizing j d with
  | nil => rfl
  | cons h t ih =>
    have head : d 0=h.kind.digit O j := by
      have atHead := correct 0 (by simp)
      change d 0=h.kind.digit O (j+0) at atHead
      exact atHead
    have tail (i : ℕ) (hi : i < t.length) : d (i+1)=t[i].kind.digit O (j+1+i) := by
      have atTail := correct (i+1) (by simpa using hi)
      change d (i+1)=t[i].kind.digit O (j+(i+1)) at atTail
      simpa only [show j+(i+1)=j+1+i by omega] using atTail
    rw [index,bases,Slice.enc,ih (j+1) (fun i => d (i+1)) tail,head]
    rfl

theorem whole_index (O : Outside) (cs : List Cell) :
    index none O 0 cs=Slice.enc (radices (cs.map Cell.kind)) (digits (cs.map Cell.kind) O) := by
  rw [←bases_radices]
  apply index_as_enc
  intro i hi
  simp [digits,List.getD_eq_getElem?_getD,hi]

theorem rule_colours {rs : List Rule} {edges : List (ℕ × ℕ)} {cells : List Cell}
    (listed : ∀ r ∈ rs, r ∈ rules edges cells) {O : Outside} {c : ℕ → Fin 7}
    (old : ∀ e ∈ edges, paley (c e.1) (c e.2)) (ports : fits O c 0 cells) :
    ∀ r ∈ rs, r.Fits c O := by
  intro r hr
  rcases List.mem_append.1 (listed r hr) with inside | port
  · obtain ⟨e,he,rfl⟩ := List.mem_map.1 inside
    exact old e he
  · exact read_port_rules ports r port

/-- Individual finite blocks may be proved in separate modules. Their
consecutive numbering suffices to read the complete physical gate row. -/
theorem ModeRow.covers {m : PrintModel} {row : ModeRow} {chunks : List Chunk} {ks : List Kind} {rs : List Rule}
    (kinds : (m.layout row.code).cells.map Cell.kind=ks)
    (listed : ∀ r ∈ rs, r ∈ rules (m.layout row.code).direct (m.layout row.code).cells)
    (complete : row.complete m chunks=true) (checked : ∀ b ∈ chunks, row.check m b=true) :
    Covers ks rs row.bad := by
  subst ks
  intro O zero clear
  obtain ⟨c,old,ports⟩ := row.read_checked complete checked O zero (by rwa [whole_index])
  exact ⟨c,rule_colours listed old ports⟩

/-- A complete interval of prefixes suffices independently of how the
centre words and their proofs are distributed between source files. -/
theorem ModeRow.span_covers {m : PrintModel} {row : ModeRow} {ks : List Kind} {rs : List Rule}
    (kinds : (m.layout row.code).cells.map Cell.kind=ks)
    (listed : ∀ r ∈ rs, r ∈ rules (m.layout row.code).direct (m.layout row.code).cells)
    (bound : row.cut ≤ (m.layout row.code).cells.length)
    (supply : row.Span m 0 (Slice.size ((bases none 0 (m.layout row.code).cells).take row.cut))) :
    Covers ks rs row.bad := by
  subst ks
  intro O zero clear
  let cs := (m.layout row.code).cells
  have lower := index_lt none O 0 (cs.take row.cut) zero
  rw [bases_take] at lower
  obtain ⟨b,number,ok⟩ := supply _ (Nat.zero_le _) lower
  obtain ⟨c,old,ports⟩ := chunk_solution ok O zero (aligned_none O 0 cs)
    (by rwa [whole_index]) bound number
  exact ⟨c,rule_colours listed old ports⟩

end Seven.GateBits
