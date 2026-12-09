module

public import Draft.Core.ExteriorRecordIndex
public import Draft.Core.BoundedFastEntry

@[expose] public section

/-! Reading a certified exterior drawing by its directed edge mask. -/

namespace Seven.Bounded

theorem block0_valid (r : Entry) (h : r ∈ block0) : r.valid :=
  Entry.HasChecks.sound (block0_checked r h)

theorem block1_valid (r : Entry) (h : r ∈ block1) : r.valid :=
  Entry.HasChecks.sound (block1_checked r h)

theorem block2_valid (r : Entry) (h : r ∈ block2) : r.valid :=
  Entry.HasChecks.sound (block2_checked r h)

theorem block3_valid (r : Entry) (h : r ∈ block3) : r.valid :=
  Entry.HasChecks.sound (block3_checked r h)

theorem block4_valid (r : Entry) (h : r ∈ block4) : r.valid :=
  Entry.HasChecks.sound (block4_checked r h)

theorem block5_valid (r : Entry) (h : r ∈ block5) : r.valid :=
  Entry.HasChecks.sound (block5_checked r h)

theorem block6_valid (r : Entry) (h : r ∈ block6) : r.valid :=
  Entry.HasChecks.sound (block6_checked r h)

theorem block7_valid (r : Entry) (h : r ∈ block7) : r.valid :=
  Entry.HasChecks.sound (block7_checked r h)

theorem block8_valid (r : Entry) (h : r ∈ block8) : r.valid :=
  Entry.HasChecks.sound (block8_checked r h)

theorem block9_valid (r : Entry) (h : r ∈ block9) : r.valid :=
  Entry.HasChecks.sound (block9_checked r h)

theorem block10_valid (r : Entry) (h : r ∈ block10) : r.valid :=
  Entry.HasChecks.sound (block10_checked r h)

theorem block11_valid (r : Entry) (h : r ∈ block11) : r.valid :=
  Entry.HasChecks.sound (block11_checked r h)

theorem block12_valid (r : Entry) (h : r ∈ block12) : r.valid :=
  Entry.HasChecks.sound (block12_checked r h)

theorem block13_valid (r : Entry) (h : r ∈ block13) : r.valid :=
  Entry.HasChecks.sound (block13_checked r h)

theorem block14_valid (r : Entry) (h : r ∈ block14) : r.valid :=
  Entry.HasChecks.sound (block14_checked r h)

theorem block15_valid (r : Entry) (h : r ∈ block15) : r.valid :=
  Entry.HasChecks.sound (block15_checked r h)

theorem block16_valid (r : Entry) (h : r ∈ block16) : r.valid :=
  Entry.HasChecks.sound (block16_checked r h)

theorem block17_valid (r : Entry) (h : r ∈ block17) : r.valid :=
  Entry.HasChecks.sound (block17_checked r h)

theorem block18_valid (r : Entry) (h : r ∈ block18) : r.valid :=
  Entry.HasChecks.sound (block18_checked r h)

theorem block19_valid (r : Entry) (h : r ∈ block19) : r.valid :=
  Entry.HasChecks.sound (block19_checked r h)

theorem block20_valid (r : Entry) (h : r ∈ block20) : r.valid :=
  Entry.HasChecks.sound (block20_checked r h)

theorem block21_valid (r : Entry) (h : r ∈ block21) : r.valid :=
  Entry.HasChecks.sound (block21_checked r h)

theorem block22_valid (r : Entry) (h : r ∈ block22) : r.valid :=
  Entry.HasChecks.sound (block22_checked r h)

theorem block23_valid (r : Entry) (h : r ∈ block23) : r.valid :=
  Entry.HasChecks.sound (block23_checked r h)

theorem block24_valid (r : Entry) (h : r ∈ block24) : r.valid :=
  Entry.HasChecks.sound (block24_checked r h)

theorem block25_valid (r : Entry) (h : r ∈ block25) : r.valid :=
  Entry.HasChecks.sound (block25_checked r h)

theorem block26_valid (r : Entry) (h : r ∈ block26) : r.valid :=
  Entry.HasChecks.sound (block26_checked r h)

theorem block27_valid (r : Entry) (h : r ∈ block27) : r.valid :=
  Entry.HasChecks.sound (block27_checked r h)

theorem block28_valid (r : Entry) (h : r ∈ block28) : r.valid :=
  Entry.HasChecks.sound (block28_checked r h)

theorem block29_valid (r : Entry) (h : r ∈ block29) : r.valid :=
  Entry.HasChecks.sound (block29_checked r h)

theorem block30_valid (r : Entry) (h : r ∈ block30) : r.valid :=
  Entry.HasChecks.sound (block30_checked r h)

theorem from_record {m : ℕ} (h : recorded m=true) : ∃ r : Entry, r.valid ∧ m=r.mask := by
  obtain ⟨r,checked,eq⟩ := from_record_checked h
  exact ⟨r,Entry.HasChecks.sound checked,eq⟩

end Seven.Bounded
