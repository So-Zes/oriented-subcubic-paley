module

public import Draft.Core.TwoSiteData

@[expose] public section

/-!
# Testing witnesses before adding the attachment edges

A conflict contained in the subdivided obstruction works for every one
of the sixteen attachments. Check it once. In the remaining cases each
row names the appropriate witness for each attachment.
-/

namespace Seven.TwoSites
open PairTable

def coreFrame (l ms : List Edge) : List Arc := (MarkTable.expand l ms).map (Prod.map liftSlot liftSlot)

theorem core_subset (l ms : List Edge) (j : ℕ) : (coreFrame l ms).toFinset ⊆ (frame l ms j).toFinset := by
  intro e he
  apply List.mem_toFinset.2
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_toFinset.1 he))

def chosen (pool : Array Witness) (r j : ℕ) : Witness := pool[(r >>> (8*j))%256]?.getD default

def rowOK (pool : Array Witness) (r : ℕ) (l ms : List Edge) : Bool :=
  (chosen pool r 0).fits (pack (coreFrame l ms)) || (List.range 16).all fun j =>
    (chosen pool r j).fits (pack (frame l ms j))

def lightVerified (pool : Array Witness) (rows : Array ℕ) (l : List Edge) : Bool :=
  ((l.sublistsLen 4).zipIdx).all fun (ms,i) => rowOK pool (rows[i]?.getD 0) l ms

theorem lightVerified_sound {l ms : List Edge} {pool : Array Witness} {rows : Array ℕ}
    (cert : lightVerified pool rows l = true) (sub : ms.Sublist l) (len : ms.length = 4)
    (j : ℕ) (hj : j < 16) :
    ¬ Girth5 (frame l ms j).toFinset ∨ ¬ NoSharedPentagon (frame l ms j).toFinset := by
  have mem : ms ∈ l.sublistsLen 4 := len ▸ List.mem_sublistsLen_self sub
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.1 mem
  have pair : (ms,i) ∈ (l.sublistsLen 4).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    exact (List.getElem?_eq_getElem hi).trans (congrArg some eq)
  have hits := List.all_eq_true.1 cert (ms,i) pair
  change rowOK pool _ l ms = true at hits
  simp only [rowOK,Bool.or_eq_true] at hits
  rcases hits with inBase | forEach
  · rcases Witness.conflict _ inBase with short | fork
    · exact Or.inl fun g => short (g.mono (core_subset l ms j))
    · exact Or.inr fun g => fork (g.mono (core_subset l ms j))
  · exact Witness.conflict _ (List.all_eq_true.1 forEach j (List.mem_range.2 hj))

end Seven.TwoSites
