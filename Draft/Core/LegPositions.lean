module

public import Draft.Core.LegCapacity
public import Draft.Core.MoveCharges

@[expose] public section

/-!
# Numbering the selected path from its active leaf

Right truncations use reversed indices. In every other case indices agree
with the original path order. Actual vertex names and actual positions
are inverse on the chosen legs even when the cut is truncated.
-/

namespace Seven

namespace RunIndex.Selection

variable {ι : Type*} {P : RunIndex ι}

def rank (sel : P.Selection) (i : ℕ) := match sel with
  | .right .. => P.length-i
  | _ => i

def range (sel : P.Selection) : PinRange := match sel with
  | .full _ => match P.branch with | none => .fullPath P.length | some b => .fork P.length b
  | .left e _ => .truncation (P.lo e) (P.hi e)
  | .right e _ => .truncation (P.length-P.hi e) (P.length-P.lo e)

theorem rank_le (sel : P.Selection) {i : ℕ} (hi : i ≤ P.length) : sel.rank i ≤ P.length := by
  cases sel <;> simp [rank,hi]

theorem rank_rank (sel : P.Selection) {i : ℕ} (hi : i ≤ P.length) : sel.rank (sel.rank i)=i := by
  cases sel <;> simp only [rank]
  omega

end RunIndex.Selection

namespace LegCut

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {branch : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid branch} {girth : Girth5 G}

local notation "N" => u :: (mid ++ [w])
local notation "P" => legs.runIndex girth

noncomputable def pos (sel : (P).Selection) (z : ℕ) := sel.rank ((N).idxOf z)

noncomputable def atIndex (sel : (P).Selection) (i : ℕ) := routeEntry N (sel.rank i)

theorem pos_spec (sel : (P).Selection) {z : ℕ} (hz : z ∈ N) :
    pos sel z ≤ (P).length ∧ atIndex sel (pos sel z)=z := by
  have before := List.idxOf_lt_length_of_mem hz
  have size : (N).length = (P).length+1 := by change _ = (mid.length+1)+1; simp
  have bound : (N).idxOf z ≤ (P).length := by omega
  refine ⟨sel.rank_le bound,?_⟩
  rw [atIndex,pos,sel.rank_rank bound,routeEntry,getElem!_pos (N) ((N).idxOf z) before]
  exact List.getElem_idxOf before

theorem full_index (sel : (P).Selection) (ctx : TreeContext G K) : RouteIndex G K (P).length (atIndex sel) := by
  have forward := (legs.route.index ctx.oriented ctx.cubic).1
  cases sel with
  | full | left => exact forward
  | right => exact forward.invert_sites

theorem two_slots (sel : (P).Selection) (ctx : TreeContext G K) {i : ℕ} (hi : i ≤ (P).length) :
    (siteArms G (arms sel) (atIndex sel i)).card ≤ 2 := (full_index sel ctx).room ctx (by change 0 < mid.length+1; omega)
    (zone sel).outside i hi

theorem one_slot (sel : (P).Selection) (ctx : TreeContext G K) {i : ℕ} (hi : 0 < i) (bound : i<(P).length) :
    (siteArms G (arms sel) (atIndex sel i)).card ≤ 1 := (full_index sel ctx).interior_room ctx (zone sel).outside i hi bound

theorem kept_at {m : LegMove} {sel : (P).Selection} (C : MoveCatalog G K (sites sel) (arms sel))
    (hm : m ∈ C.family.moves) (head : Bool) :
    m.keep head ∈ siteArms G (arms sel) (atIndex sel (pos sel (m.keptSite head))) ∧
    m.other head ∈ siteArms G (arms sel) (atIndex sel (pos sel (m.otherSite head))) := by
  obtain ⟨key,leftSite,rightSite⟩ := C.names _ hm
  have first := (pos_spec sel ((mem_sites sel _).1 leftSite).1).2
  have last := (pos_spec sel ((mem_sites sel _).1 rightSite).1).2
  have M := C.family.valid _ hm
  have belong : m.first ∈ arms sel ∧ m.last ∈ arms sel := by
    rcases ArmZone.mem_keys.1 key with ⟨eq,h⟩ | h
    · have inA := (ArmZone.mem_singles.1 h).1
      change m.first=m.last at eq
      change m.first ∈ arms sel at inA
      exact ⟨inA,eq ▸ inA⟩
    · exact (Finset.mem_filter.1 h).2
  have same : Nb G m.firstSite m.first ∧ Nb G m.lastSite m.last := by
    rcases M.shape with ⟨eq,h,_,_,star⟩ | ⟨run,_,_⟩
    · exact ⟨star.nb₁.symm, by simpa only [←eq,←h] using star.nb₁.symm⟩
    · exact ⟨run.left.symm,run.right.symm⟩
  have a : m.first ∈ siteArms G (arms sel) (atIndex sel (pos sel m.firstSite)) :=
    Finset.mem_filter.2 ⟨belong.1,first.symm ▸ same.1⟩
  have b : m.last ∈ siteArms G (arms sel) (atIndex sel (pos sel m.lastSite)) :=
    Finset.mem_filter.2 ⟨belong.2,last.symm ▸ same.2⟩
  cases head
  · exact ⟨b,a⟩
  · exact ⟨a,b⟩

end LegCut
end Seven
