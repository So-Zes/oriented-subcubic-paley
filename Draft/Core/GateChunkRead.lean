module

public import Draft.Core.GateChunkIndex

@[expose] public section

/-! # Reading a checked prefix block at actual gate colours -/

namespace Seven.GateBits

open GateTable

private theorem local_bad {bad : List ℕ} {w n width : ℕ} (h : w ∈ badInside bad n width) : n*width+w ∈ bad := by
  obtain ⟨a,ha,eq⟩ := List.mem_filterMap.1 h
  split at eq
  · rename_i both
    have lower : n*width ≤ a := of_decide_eq_true (Bool.and_eq_true_iff.1 both).1
    obtain rfl : a-n*width=w := Option.some.inj eq
    exact (show n*width+(a-n*width)=a by omega).symm ▸ ha
  · contradiction

theorem chunk_solution {signs : Option ℕ} {edges : List (ℕ×ℕ)} {cs : List Cell} {bad : List ℕ}
    {k : ℕ} {block : Chunk} (table : goodChunk signs edges cs k bad block=true)
    (O : Outside) (zero : O.first 0=0) (sync : aligned signs O 0 cs) (clear : index signs O 0 cs ∉ bad)
    (bound : k ≤ cs.length) (number : block.number=index signs O 0 (cs.take k)) :
    ∃ c : ℕ → Fin 7, (∀ e ∈ edges, paley (c e.1) (c e.2)) ∧ fits O c 0 cs := by
  let width := Slice.size ((bases signs 0 cs).drop k)
  let t := index signs O k (cs.drop k)
  have widthEq : Slice.size (bases signs k (cs.drop k))=width := by simpa [width] using congrArg Slice.size (bases_drop (signs:=signs) cs 0 k)
  have tSmall : t < width := widthEq ▸ index_lt signs O k (cs.drop k) zero
  have kEq : index signs O 0 cs=block.number*width+t := by
    simpa only [Nat.zero_add,←number,widthEq,t] using index_split (signs:=signs) O cs 0 k
  have raw := congrArg (fun z : ℕ => z.testBit t) (beq_iff_eq.1 table)
  change (fibreCover signs edges cs k block.number block.words ||| errors (badInside bad block.number width)).testBit t=(2^width-1).testBit t at raw
  rw [Nat.testBit_or,Nat.testBit_two_pow_sub_one,decide_eq_true tSmall,Bool.or_eq_true] at raw
  have good := raw.resolve_right (fun h => clear (kEq.symm ▸ local_bad ((exception_bit ..).1 h)))
  clear raw table
  rw [number] at good
  generalize block.words=ws at good
  induction ws with
  | nil => simp [fibreCover] at good
  | cons w ws ih =>
    rw [fibreCover,Nat.testBit_or,Bool.or_eq_true] at good
    rcases good with hit | tail
    · by_cases okay : direct edges w=true
      · rw [ite_eq_left okay] at hit
        exact ⟨colour w,fun e he => (palette_arc_iff ..).1 (List.all_eq_true.1 okay e he),
          fibre_fits zero 0 k cs bound sync (by simpa only [Nat.zero_add] using hit)⟩
      · simp [okay] at hit
    · exact ih tail

/-- The consecutively numbered finite blocks cover the global mixed-radix
row and leave exactly its certified list as possible exceptions. -/
theorem ModeRow.read_checked {m : PrintModel} {row : ModeRow} {chunks : List Chunk}
    (complete : row.complete m chunks=true) (checked : ∀ b ∈ chunks, row.check m b=true)
    (O : Outside) (zero : O.first 0=0) (clear : index none O 0 (m.layout row.code).cells ∉ row.bad) :
    ∃ c : ℕ → Fin 7, (∀ e ∈ (m.layout row.code).direct, paley (c e.1) (c e.2)) ∧
      fits O c 0 (m.layout row.code).cells := by
  let cs := (m.layout row.code).cells
  have info := Bool.and_eq_true_iff.1 complete
  have bound : row.cut ≤ cs.length := of_decide_eq_true info.1
  have slots : chunks.map Chunk.number=List.range (Slice.size ((bases none 0 cs).take row.cut)) := beq_iff_eq.1 info.2
  have inside : index none O 0 (cs.take row.cut) ∈ chunks.map Chunk.number := by
    rw [slots,List.mem_range,←bases_take]
    exact index_lt none O 0 (cs.take row.cut) zero
  obtain ⟨b,hb,number⟩ := List.mem_map.1 inside
  apply chunk_solution (checked b hb) O zero _ clear bound number
  have align (j : ℕ) (es : List Cell) : aligned none O j es := by
    induction es generalizing j with
    | nil => trivial
    | cons e es ih => exact ⟨fun _ h => by contradiction,ih _⟩
  exact align 0 cs

end Seven.GateBits
