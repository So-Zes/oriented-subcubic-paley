module

public import Draft.Core.OpenMoveVariables
public import Draft.Core.OpenArmLinks
public import Draft.Core.WordOwnerOrder
public import Draft.Core.WordSiteStars

@[expose] public section

/-! # Spanning runs and the shared arm occupy incompatible leaf ports

An unconverted run has opposite arm-to-site directions at its two
ends. A shared arm has equal directions at its two leaves, and the
two available arms at one leaf also have equal directions.
-/

namespace Seven.LegCut

open Finset PathWord

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "I" => legs.runIndex girth
local notation "V" => sites sel
local notation "v" => atIndex sel

def Spans (sel : (I).Selection) (m : LegMove) := (pos sel m.firstSite=0 ∧ pos sel m.lastSite=sel.extent) ∨
  (pos sel m.firstSite=sel.extent ∧ pos sel m.lastSite=0)

theorem full_extent {D : ℕ} (path : sel.range=.fullPath D) : sel.extent=D := by
  cases sel with
  | full spec =>
    cases h : (I).branch with
    | none =>
      have eq : PinRange.fullPath (I).length=.fullPath D := by simpa only [RunIndex.Selection.range,h] using path
      exact PinRange.fullPath.inj eq
    | some b =>
      simp only [RunIndex.Selection.range,h] at path
      contradiction
  | left | right => contradiction

include ctx d clean in
theorem full_spans {D : ℕ} (path : sel.range=.fullPath D) {m : LegMove} (hm : m ∈ C.openRuns) : Spans sel m := by
  obtain ⟨on,pair,_⟩ := mem_filter.1 hm
  have profile := run_shape T ctx d clean on pair
  rw [path,←full_extent path] at profile
  change min _ _=0 ∧ max _ _=sel.extent at profile
  unfold Spans
  omega

include ctx d clean in
theorem shared_ports {n : ℕ} (fail : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    {a : ℕ} (used : a ∈ C.sharedVariables) : sel.extent=(I).length ∧ ∃ q s,
    Star G a (v 0) (v sel.extent) q ∧ SArc G s a (v 0) ∧ SArc G s a (v sel.extent) ∧ SArc G (!s) a q ∧
      q ∉ K ∧ q ∉ arms sel := by
  obtain ⟨x,hx,y,hy,apart,ax,ay⟩ := C.shared_sites (zone sel) used
  have arm : a ∈ arms sel := (mem_sdiff.1 (mem_sdiff.1 used).1).1
  obtain ⟨extent,first,last⟩ := shared_ends ctx fail S ends arm hx hy apart ax ay
  have distinct : v 0≠v sel.extent := fun eq => by
    have numbered := (full_index sel ctx).distinct 0 (Nat.zero_le _) sel.extent sel.extent_le eq
    have h := extent_pos sel
    omega
  exact ⟨extent,shared_open_ports (zone sel) ctx d clean arm (entry_inside sel (Nat.zero_le _))
    (entry_inside sel le_rfl) distinct first last⟩

include ctx d clean in
theorem shared_no_span {n : ℕ} (fail : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    {a : ℕ} (used : a ∈ C.sharedVariables) {m : LegMove} (hm : m ∈ C.openRuns) (span : Spans sel m) : False := by
  obtain ⟨_,_,s,_,start,last,_⟩ := shared_ports (T:=T) (ctx:=ctx) (d:=d) (clean:=clean) (C:=C) fail S ends used
  obtain ⟨active,pair,_⟩ := mem_filter.1 hm
  obtain ⟨_,site₁,site₂⟩ := T.names _ active
  have xAt := (pos_spec sel ((mem_sites sel _).1 site₁).1).2
  have yAt := (pos_spec sel ((mem_sites sel _).1 site₂).1).2
  obtain ⟨run,_,_⟩ := (T.family.valid _ active).shape.resolve_left (fun z => pair z.1)
  obtain ⟨xu,vy⟩ := run.site_directions clean
  have out : a ∉ V := fun h => (zone sel).outside _ (mem_sdiff.1 (mem_sdiff.1 used).1).1 ((zone sel).sites h)
  have off₁ : m.first ∉ V := fun h => run.leftOut ((zone sel).sites h)
  have off₂ : m.last ∉ V := fun h => run.rightOut ((zone sel).sites h)
  have equal₁ := endpoint_types sel ctx (extent_pos sel) off₁ out
  have equal₂ := endpoint_types sel ctx (extent_pos sel) off₂ out
  have true' := (sarc_true.2 xu).eq_dir ctx.oriented
  have false' := (sarc_false.2 vy).eq_dir ctx.oriented
  rcases span with ⟨lo,hi⟩ | ⟨hi,lo⟩
  · rw [lo] at xAt
    rw [hi] at yAt
    rw [←xAt] at true' xu
    rw [←yAt] at false' vy
    have yes : true=s := true'.trans ((equal₁.1 (Nb.of_mem xu) start.nb).trans (start.eq_dir ctx.oriented).symm)
    have no : false=s := false'.trans ((equal₂.2 (Nb.of_mem' vy) last.nb).trans (last.eq_dir ctx.oriented).symm)
    exact Bool.false_ne_true (no.trans yes.symm)
  · rw [hi] at xAt
    rw [lo] at yAt
    rw [←xAt] at true' xu
    rw [←yAt] at false' vy
    have yes : true=s := true'.trans ((equal₁.2 (Nb.of_mem xu) last.nb).trans (last.eq_dir ctx.oriented).symm)
    have no : false=s := false'.trans ((equal₂.1 (Nb.of_mem' vy) start.nb).trans (start.eq_dir ctx.oriented).symm)
    exact Bool.false_ne_true (no.trans yes.symm)

end Seven.LegCut
