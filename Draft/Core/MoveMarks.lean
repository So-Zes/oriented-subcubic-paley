module

public import Draft.Core.MoveChoices
public import Draft.Core.MoveCatalog

@[expose] public section

/-!
# The actual ordinary marks left by all pins and run conversions

Every remaining private arm belongs to a unique physical move. Its two
ports are supported by the new shore graph, and the private arm and its
path owner are absent from that graph. These stars give the marked-arm
family used for the physical open word.
-/

namespace Seven.MoveFamily.Choices

open Finset

variable {G : ArcPin.ArcSet} {K X V A : Finset ℕ} {F : MoveFamily G K X} {ps : List ArcPin}
    (C : F.Choices ps)

def marks : Finset MarkNames := F.moves.biUnion fun m => (m.residual (C.mode m)).toFinset

def arms : Finset ℕ := C.marks.image MarkNames.arm

@[simp] theorem mem_marks {c : MarkNames} : c ∈ C.marks ↔ ∃ m ∈ F.moves, m.residual (C.mode m) = some c := by
  simp [marks]

private theorem unretained {c : MarkNames} (o : Oriented G) (hc : c ∈ C.marks) : c.arm ∉ middles ps := by
  intro bad
  obtain ⟨m,hm,hit⟩ := (C.mem_marks).1 hc
  obtain ⟨_,am,_,_,_,other⟩ := (F.valid m hm).residual o hit
  obtain ⟨p,hp,eq⟩ := mem_image.1 bad
  obtain ⟨t,ht,s,mode,defined⟩ := C.all p (List.mem_toFinset.1 hp)
  have eq' : (t.pin s).middle = c.arm := (congrArg ArcPin.middle defined).trans eq
  have atT : c.arm ∈ t.arms := eq' ▸ t.pin_arm s
  obtain rfl := F.private_arms _ hm _ ht c.arm am atT
  exact other s mode eq'.symm

theorem occurrence {c : MarkNames} (o : Oriented G) (hc : c ∈ C.marks) :
    c.Realised G ∧ c.arm ∈ X ∧ c.arm ∉ K ∧ c.reverse ∈ ArcPin.expandAll ps F.graph := by
  obtain ⟨m,hm,hit⟩ := C.mem_marks.1 hc
  obtain ⟨star,arm,away,_,rev,_⟩ := (F.valid m hm).residual o hit
  exact ⟨star,(F.valid m hm).removed arm,away,C.retained hm rev⟩

private theorem no_private {c : MarkNames} (o : Oriented G) (hc : c ∈ C.marks) :
    c.arm ∉ supp (ArcPin.expandAll ps F.graph) := by
  intro inH
  rcases mem_union.1 (C.support inH) with old | fresh
  · exact (mem_sdiff.1 (F.support old)).2 (C.occurrence o hc).2.1
  · exact C.unretained o hc fresh

include C in
theorem middle_outside (o : Oriented G) {b : ℕ} (hb : b ∈ middles ps) : b ∉ K := by
  obtain ⟨p,hp,eq⟩ := mem_image.1 hb
  obtain ⟨m,hm,s,_,rfl⟩ := C.all p (List.mem_toFinset.1 hp)
  rw [← eq]
  have shape := (F.valid m hm).shape
  rcases shape with ⟨same,_,_,out,_⟩ | ⟨run,_,_⟩
  · rw [LegMove.pin,ite_eq_left same]
    exact out
  · cases s with
    | false => simpa [LegMove.pin,o.ne run.middle] using run.rightOut
    | true => simpa [LegMove.pin,o.ne run.middle] using run.leftOut

private noncomputable def atArm (b : ℕ) : MarkNames :=
  if h : ∃ c ∈ C.marks, c.arm = b then Classical.choose h else ⟨0,0,b,0⟩

private theorem lookup {b : ℕ} (hb : b ∈ C.arms) : C.atArm b ∈ C.marks ∧ (C.atArm b).arm = b := by
  have h := mem_image.1 hb
  simpa only [atArm,dite_eq_left h] using Classical.choose_spec h

variable {T : MoveCatalog G K V A}

/-- The geometric marked-arm input after any physical sequence of admissible
pins, including previously paired arms in converted terminal runs. -/
noncomputable def marked (C : T.family.Choices ps) (zone : ArmZone G K V A) (o : Oriented G) :
    PathWord.MarkedArms G (ArcPin.expandAll ps T.family.graph) V C.arms := by
  let H := ArcPin.expandAll ps T.family.graph
  have apart : Disjoint (supp H) (V ∪ C.arms) := by
    apply disjoint_left.2
    intro b hb bad
    rcases mem_union.1 bad with site | arm
    · rcases mem_union.1 (C.support hb) with old | fresh
      · exact (mem_sdiff.1 (T.family.support old)).2 (mem_union_left _ site)
      · exact C.middle_outside o fresh (zone.sites site)
    · obtain ⟨c,hc,eq⟩ := mem_image.1 arm
      exact C.no_private o hc (eq.symm ▸ hb)
  have data (b : ℕ) (hb : b ∈ C.arms) := C.occurrence o (C.lookup hb).1
  let M : SmoothFamily G (V ∪ C.arms) :=
    { arms := C.arms, left := fun b => (C.atArm b).left, right := fun b => (C.atArm b).right,
      removed := subset_union_right,
      left_out := fun b hb => disjoint_left.1 apart (snd_mem_supp (data b hb).2.2.2),
      right_out := fun b hb => disjoint_left.1 apart (fst_mem_supp (data b hb).2.2.2),
      incoming := fun b hb => by simpa only [(C.lookup hb).2] using (data b hb).1.incoming,
      outgoing := fun b hb => by simpa only [(C.lookup hb).2] using (data b hb).1.outgoing }
  refine { family := M, arm_eq := rfl, apart := ?_, owner := fun b => (C.atArm b).owner, owner_mem := ?_,
           star := fun b hb => by
             change Star G b (C.atArm b).owner (C.atArm b).left (C.atArm b).right
             simpa only [(C.lookup hb).2] using (data b hb).1.star,
           reversed := fun b hb => (data b hb).2.2.2, exterior := apart }
  · apply disjoint_left.2
    intro b site arm
    exact (data b arm).2.2.1 ((C.lookup arm).2.symm ▸ zone.sites site)
  · intro b hb
    obtain ⟨m,hm,hit⟩ := C.mem_marks.1 (C.lookup hb).1
    have owner := ((T.family.valid m hm).residual o hit).2.2.2.1
    exact owner.elim (fun eq => eq.symm ▸ (T.names m hm).2.1) (fun eq => eq.symm ▸ (T.names m hm).2.2)

/-- The reverse edge of each residual mark is a required arc of an actual
move, including when it joins an old port to a retained run arm. -/
theorem marked_shore (C : T.family.Choices ps) (zone : ArmZone G K V A) (o : Oriented G)
    {a : ℕ} (ha : a ∈ C.arms) :
    ∃ m ∈ T.family.moves, (C.marked zone o).family.edge a ∈ m.shore (C.mode m) := by
  obtain ⟨m,hm,hit⟩ := C.mem_marks.1 (C.lookup ha).1
  refine ⟨m,hm,?_⟩
  change (C.atArm a).reverse ∈ m.shore (C.mode m)
  exact ((T.family.valid m hm).residual o hit).2.2.2.2.1

end Seven.MoveFamily.Choices
