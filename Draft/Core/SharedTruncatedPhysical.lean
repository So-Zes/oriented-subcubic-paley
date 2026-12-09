module

public import Draft.Core.SharedTruncationTable
public import Draft.Core.TruncatedSuffix
public import Draft.Core.PairOpenEnds
public import Draft.Core.WordHalves

@[expose] public section

/-! # Reading the E suffix on the original shared arm and run ports -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.PathWord.OpenWord

open Finset

def SharedSeed [OneOpen.Tables scalarRows] (W : OpenWord) (f : ℕ → Colour) (k a b shared : ℕ) (r q : Colour) : Prop :=
  ∃ U : OneOpen.Front, OneOpen.Covered false false U ∧ ∀ j A B x,
    paley A r → paley q B → paley B A → x ∈ U j →
    ∃ g : ℕ → Colour, (∀ z, z ∉ W.openArms → g z=f z) ∧ g shared=OneOpen.arm j ∧ g a=A ∧ g b=B ∧
      QMap W.links g ∧ x ∈ front (W.palette g) (segment W.path 0 k) univ

end Seven.PathWord.OpenWord

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable {T : MoveCatalog G K (sites sel) (arms sel)} (ctx : TreeContext G K)
    {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel
local notation "bond" => RouteIndex.bond G v

include ctx in
theorem mixed_end_sign {b : ℕ} (mixed : ¬Pure G (v sel.extent)) (edge : Nb G b (v sel.extent)) (off : b ∉ V) :
    bond (sel.extent-1)=!(dir G b (v sel.extent)) := by
  have pos := extent_pos sel
  obtain ⟨p,q,star,offP,offQ⟩ := (endpoint_stars sel ctx).2
  have pEq := (endpoint_types sel ctx pos offP off).2 star.nb₂.symm edge
  have qEq := (endpoint_types sel ctx pos offQ off).2 star.nb₃.symm edge
  unfold RouteIndex.bond
  rw [show sel.extent-1+1=sel.extent by omega]
  have different : dir G (v (sel.extent-1)) (v sel.extent)≠dir G b (v sel.extent) := by
    intro eq
    have p := (sarc_dir star.nb₂.symm).symm
    have q := (sarc_dir star.nb₃.symm).symm
    have prev := (sarc_dir star.nb₁.symm).symm
    rw [pEq] at p
    rw [qEq] at q
    rw [eq] at prev
    exact mixed (star.pure_iff.2 ⟨_,prev,p,q⟩)
  exact Bool.eq_not_of_ne different

private theorem delta_in : ∀ r : Colour, ∀ j : OneOpen.Slot, paley (r-OneOpen.arm j) r := by decide +kernel

theorem shared_truncated_finish [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    {k l a b D q r outer : ℕ} {s δ : Bool} (shape : sel.range=.truncation k l) (gap : k+2≤l)
    (aOpen : a ∈ C.openVariables) (bOpen : b ∈ C.openVariables) (dOpen : D ∈ C.openVariables) (sep : D≠b)
    (start : SArc G s a (v k)) (finish : SArc G (!s) b (v l)) (edge : SArc C.conditions s q r)
    (shared : SArc G δ D (v l)) (mixed : ¬Pure G (v l))
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (seed : ∀ f, QMap C.conditions f → ∀ (Y : ColourChange) (e : TwoOpen.Family),
      TwoOpen.isE e=true → Y.sign δ=true → Y.labels (f outer)=0 → Y.labels (f r)=TwoOpen.origin e →
      (Y.word (C.word (zone sel) ctx.oriented xs last)).SharedSeed (Y.labels ∘ f) k a b D (Y.labels (f r)) (Y.labels (f q))) :
    (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  have positive := (sel.anchor_start shape).1
  have total := sel.truncation_extent shape
  have off {z : ℕ} (h : z ∈ C.openVariables) : z ∉ V :=
    fun he => (zone sel).outside _ (mem_sdiff.1 h).1 ((zone sel).sites he)
  have typeEq := (endpoint_types sel ctx (extent_pos sel) (off bOpen) (off dOpen)).2
  rw [total] at typeEq
  have reverseType : (!s)=δ := (finish.eq_dir ctx.oriented).trans ((typeEq finish.nb shared.nb).trans (shared.eq_dir ctx.oriented).symm)
  have inner := interior_with_open (T:=T) (ctx:=ctx) (C:=C) positive (by omega) aOpen start.nb
  have noMark : a ∉ C.arms := fun h => (mem_sdiff.1 aOpen).2 (mem_union_left _ h)
  have back := mixed_end_sign ctx (total.symm ▸ mixed) (total.symm ▸ shared.nb) (off dOpen)
  rw [total,←shared.eq_dir ctx.oriented] at back
  have prev := (full_index sel ctx).next (l-1) (by have h := sel.extent_le; omega)
  rw [show l-1+1=l by omega] at prev
  apply OpenWord.certificate_of_normalized
  intro f required
  obtain ⟨Y,e,eType,straight,zero,canonical⟩ := ColourChange.shared_starts (f outer) (f r) δ
  let W := Y.word (C.word (zone sel) ctx.oriented xs last)
  have chart := word_chart ctx C order Y
  have startType : Y.sign s=false := by
    have rel := congrArg Y.sign reverseType
    rw [Y.sign_not,straight] at rel
    exact Bool.not_inj (y:=false) rel
  have cutSign : Y.sign (bond k)=true := by
    have rel := congrArg Y.sign ((start.eq_dir ctx.oriented).trans (internal_signs sel ctx positive (by omega) start.nb).1)
    rw [startType,Y.sign_not] at rel
    exact (Bool.not_inj (x:=true) rel).symm
  have lastSign : Y.sign (bond (l-1))=false := by rw [back,Y.sign_not,straight,Bool.not_true]
  have endEdge : paley (TwoOpen.origin e) (Y.labels (f q)) := by
    have h : incident (Y.sign s) (Y.labels (f q)) (Y.labels (f r)) :=
      (Y.law s (f q) (f r)).2 (required.sarc edge)
    simpa only [startType,canonical,incident_false] using h
  obtain ⟨U,coverage,supply⟩ := seed f required Y e eType straight zero canonical
  obtain ⟨cs,words⟩ := fixed_after_cut ctx C failure S ends shape (i:=k+1) (by omega) (by omega)
    order Y f (by simpa using cutSign)
  let initial := TwoOpen.SharedEnd.initial (TwoOpen.origin e) U
  have alive := TwoOpen.SharedEnd.read_all eType (TwoOpen.SharedEnd.starts eType coverage) cs
  have read := words (Y.labels ∘ f) (fun _ _ => rfl)
  rw [←total] at read
  have tailType := fixed_last_sign ctx C order Y (i:=k+1) (by omega) _ read initial
  rw [total,lastSign] at tailType
  rw [show (FixedRows.scan true (TwoOpen.SharedEnd.initial (TwoOpen.origin e) U) cs).1=false from tailType] at alive
  obtain ⟨p,x,B,hit,dx,qb,ba,bx⟩ := TwoOpen.SharedEnd.close eType alive endEdge
  obtain ⟨z,atZ,can⟩ := TwoOpen.SharedEnd.origin_colour (TwoOpen.origin e) U cs p hit
  obtain ⟨g,keep,gD,gA,gB,links,atCut⟩ := supply (TwoOpen.first p) (TwoOpen.origin e-OneOpen.arm (TwoOpen.second p))
    B z (canonical.symm ▸ delta_in _ _) qb ba atZ
  have agree : ∀ w, w ∉ C.openVariables → g w=Y.labels (f w) := keep
  have atI : W.palette g (v k)=row false (TwoOpen.origin e-OneOpen.arm (TwoOpen.second p)) := by
    rw [C.changed_inner (zone sel) ctx.oriented Y f g agree inner]
    simp only [MoveFamily.Choices.changedContact,ite_eq_right noMark,←start.eq_dir ctx.oriented,startType,gA]
  have ready : TwoOpen.SharedEnd.initial (TwoOpen.origin e) (fun _ => {z}) p ⊆
      OpenWord.front (W.palette g) (segment W.path 0 (k+1)) univ := by
    rw [←segment_join W.path (Nat.zero_le k) (Nat.le_succ k),OpenWord.front_append,
      chart.head (Nat.lt_succ_self k) (by omega),show segment W.path (k+1) (k+1)=[] by simp [PathWord.segment]]
    change _ ⊆ spread (Y.sign (bond k)) (OpenWord.front (W.palette g) (segment W.path 0 k) univ ∩ W.palette g (v k))
    rw [atI,cutSign]
    intro y hy
    obtain ⟨z',pair,arrow⟩ := mem_spread.1 hy
    obtain ⟨single,letter⟩ := mem_inter.1 pair
    have eq : z'=z := mem_singleton.1 single
    exact mem_spread.2 ⟨z,mem_inter.2 ⟨atCut,eq ▸ letter⟩,eq ▸ arrow⟩
  have reached := FixedRows.propagate (words g agree) (TwoOpen.SharedEnd.initial (TwoOpen.origin e) (fun _ => {z})) p _ ready can
  have allPath : segment W.path 0 l=W.path := by rw [←total,←chart.length,segment_all]
  have pathHit : x ∈ OpenWord.front (W.palette g) W.path univ := by
    rw [←allPath,←segment_join W.path (Nat.zero_le (k+1)) (by omega : k+1≤l),OpenWord.front_append]
    exact reached
  have endPal := pair_end_palette (xs:=xs) (last:=last) C (zone sel) ctx Y f dOpen bOpen
    (entry_inside sel total.ge) (entry_inside sel (i:=l-1) (by omega)) prev.symm shared.nb.symm finish.nb.symm sep g agree
  have terminal : x ∈ W.palette g last := by
    rw [chart.finish,total,endPal,←shared.eq_dir ctx.oriented,←finish.eq_dir ctx.oriented,reverseType,straight,gD,gB]
    exact mem_inter.2 ⟨mem_row.2 (incident_true.2 dx),mem_row.2 (incident_true.2 bx)⟩
  exact ⟨Y,g,keep,links,x,mem_inter.2 ⟨pathHit,terminal⟩⟩

end Seven.LegCut
