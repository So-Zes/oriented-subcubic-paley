module

public import Draft.Core.GateTransferReceipt
public import Draft.Core.GateSymmetryAttachment
public import Draft.Core.GateSuppressedTable
public import Draft.Core.GatePublishedFullRead

@[expose] public section

/-! # Transporting a signed exterior colouring and restoring its numbered gate -/

namespace Seven.GateSheet.Transfer

open GateTable GateCore

private theorem at_run (ks : List GateMirror.Kind) (j : Nat) :
    (ks.map RefereeRows.kind)[j]? = some Kind.run ↔ ks[j]? = some GateMirror.Kind.run := by
  rw [List.getElem?_map]
  cases ks[j]? with
  | none => simp
  | some k => cases k <;> simp [RefereeRows.kind]

private theorem default_kind (ks : List GateMirror.Kind) (j : Nat) :
    (ks.map RefereeRows.kind).getD j .mark = RefereeRows.kind (ks.getD j .mark) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ks[j]? <;> rfl

private theorem digit_eq (ks : List GateMirror.Kind) (O : Outside) (j : Nat) :
    digits (ks.map RefereeRows.kind) O j = digit j (ks.getD j .mark) (O.toward j) (O.first j) (O.last j) := by
  rw [digits,default_kind]
  cases ks.getD j .mark <;> rfl

theorem physical_order (n : Seven.GateSheet.Names) (ks kt : List GateMirror.Kind) (h : respects n ks kt = true) :
    n.actual.respects (ks.map RefereeRows.kind) (kt.map RefereeRows.kind) = true := by
  simpa only [GateRenaming.respects,Names.actual,respects,List.length_map,at_run] using h

theorem physical_first (ks : List GateMirror.Kind) (h : ks[0]? ≠ some .run) :
    (ks.map RefereeRows.kind)[0]? ≠ some Kind.run := fun f => h ((at_run _ _).1 f)

private theorem opposite_digit (b : Bool) (k : GateMirror.Kind) (x : Nat) :
    turnedDigit b (RefereeRows.kind k) x = reversedDigit b k x := by
  cases k <;> rfl

theorem physical_reversal (ks : List GateMirror.Kind) (w : Nat) :
    turnedCode (ks.map RefereeRows.kind) w = reversedWord ks w := by
  simp only [turnedCode,reversedWord,RefereeRows.radices_eq,default_kind,RefereeRows.fetch_eq,opposite_digit]

theorem physical_reindex (n : Seven.GateSheet.Names) (ks kt : List GateMirror.Kind) (w : Nat) :
    n.actual.wordBack (ks.map RefereeRows.kind) (kt.map RefereeRows.kind) w = reindex n.ports ks kt w := by
  have left (i : Nat) : (readOutside (ks.map RefereeRows.kind) w).first i =
      Fin.ofNat 7 ((GateMirror.Port.first i).read ks w) :=
    congrArg (Fin.ofNat 7) (RefereeRows.read_eq ks w (.first i))
  have right (i : Nat) : (readOutside (ks.map RefereeRows.kind) w).last i =
      Fin.ofNat 7 ((GateMirror.Port.last i).read ks w) :=
    congrArg (Fin.ofNat 7) (RefereeRows.read_eq ks w (.last i))
  have sense (i : Nat) : (readOutside (ks.map RefereeRows.kind) w).toward i =
      GateMirror.readSign i (GateMirror.fetch (GateMirror.radices ks) w i) := by
    change GateMirror.readSign i (fetch (radices (ks.map RefereeRows.kind)) w i) = _
    rw [RefereeRows.radices_eq,RefereeRows.fetch_eq]
  simp only [GateRenaming.wordBack,reindex,RefereeRows.radices_eq,GateStar.shifted,
    GateRenaming.targetOutside,Names.actual,left,right,sense]
  apply congrArg (Slice.enc (GateMirror.radices kt))
  funext j
  exact digit_eq kt _ j

theorem packed_reversal (j : GateCore.Tag) (w : Nat) (bad : List Nat) :
    bad.map (turnedCode (GateCore.packedStencil j w).kinds) =
      bad.map (reversedWord (stencil GateBits.models[j.val]! w).kinds) := by
  rw [packed_kinds]
  exact List.map_congr_left fun x _ => physical_reversal _ x


private theorem misses_rule (t : Tip) (r : GateMirror.Rule) (h : t.misses r = true) :
    (RefereeRows.rule r).missesSite t.removed := by
  cases r with
  | direct x y =>
    change x≠t.removed ∧ y≠t.removed
    exact of_decide_eq_true h
  | port _ x y _ =>
    change x≠t.removed ∧ y≠t.removed
    exact of_decide_eq_true h

private theorem reversed_rules (rs : List GateMirror.Rule) :
    (rs.map turned).map RefereeRows.rule = (rs.map RefereeRows.rule).map Rule.turned := by
  simp only [List.map_map,Function.comp_def,turned_rule]

private theorem read {S D : GateMirror.Stencil} {old new : List Nat} (receipt : Receipt S D old new)
    (source : Covers (S.kinds.map RefereeRows.kind) (S.rules.map RefereeRows.rule) old)
    (tags : (S.rules.map RefereeRows.rule).all (Rule.tagged (S.kinds.map RefereeRows.kind)) = true) :
    Covers (D.kinds.map RefereeRows.kind) (D.rules.map RefereeRows.rule) new := by
  obtain ⟨a,n,addresses,order,geometry,images⟩ := receipt
  have sent (w : Nat) (mem : w ∈ old) : a.image n S.kinds D.kinds w ∈ new :=
    imagesHit_mem (f := fun x => a.image n S.kinds D.kinds x) (addresses := addresses) images w mem
  have orderOK := physical_order n S.kinds D.kinds order
  cases a with
  | reverse =>
    obtain ⟨head,matching⟩ := Bool.and_eq_true_iff.1 geometry
    have found := GateSheet.Names.valid (n := n) matching
    rw [reversed_rules] at found
    apply n.actual.covered (source.turned (physical_first _ (of_decide_eq_true head)) tags) found orderOK
    intro x member
    obtain ⟨w,hw,rfl⟩ := List.mem_map.1 member
    rw [physical_reindex,physical_reversal]
    exact sent w hw
  | restore t =>
    obtain ⟨shape,all⟩ := Bool.and_eq_true_iff.1 geometry
    obtain ⟨distinct,matching⟩ := Bool.and_eq_true_iff.1 shape
    have different : t.previous ≠ t.removed ∧ t.next ≠ t.removed := of_decide_eq_true distinct
    have shortCover : Covers (D.kinds.map RefereeRows.kind) ((t.shortRules D.rules).map RefereeRows.rule) new := by
      apply n.actual.covered source (GateSheet.Names.valid (n := n) matching) orderOK
      intro w hw
      rw [physical_reindex]
      exact sent w hw
    apply shortCover.expand_tip different.1 different.2 List.mem_cons_self
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.1 hq
    rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 all r hr) with onChain | outside
    · apply Or.inl
      exact List.mem_map_of_mem (f := RefereeRows.rule) (of_decide_eq_true onChain : r ∈ t.chain)
    · apply Or.inr
      have kept : r ∈ t.shortRules D.rules := List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hr,outside⟩)
      exact ⟨List.mem_map_of_mem (f := RefereeRows.rule) kept,misses_rule t r outside⟩

/-- The numerical page can be reused at any physical occurrence with this
printed rule set and these signed exterior indices. -/
theorem Receipt.covers {i j : Tag} {u v : Nat} {old new : List Nat}
    (receipt : Receipt (stencil GateBits.models[i.val]! u) (stencil GateBits.models[j.val]! v) old new)
    (source : Covers (packedStencil i u).kinds (packedStencil i u).rules old) :
    Covers (packedStencil j v).kinds (packedStencil j v).rules new := by
  have tags := (packedStencil i u).tagged
  rw [packed_kinds,packed_rules] at source tags ⊢
  exact read receipt source tags

/-- The source may already be the opposite alpha model. Its public list of
exceptions is the reversal of the printed forward list. -/
theorem Receipt.covers_from_opposite {j : Tag} {u v : Nat} {old new : List Nat}
    (receipt : Receipt (stencil GateBits.models[10]! u) (stencil GateBits.models[j.val]! v)
      (old.map (reversedWord (stencil GateBits.models[1]! u).kinds)) new)
    (source : Covers (packedStencil 10 u).kinds (packedStencil 10 u).rules
      (old.map (turnedCode (packedStencil 1 u).kinds))) :
    Covers (packedStencil j v).kinds (packedStencil j v).rules new := by
  apply receipt.covers (i := 10)
  have same := packed_reversal (1 : Tag) u old
  change old.map (turnedCode (packedStencil 1 u).kinds) =
    old.map (reversedWord (stencil GateBits.models[1]! u).kinds) at same
  rwa [←same]

end Seven.GateSheet.Transfer
