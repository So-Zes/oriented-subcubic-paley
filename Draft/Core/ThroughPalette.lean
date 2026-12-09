module

public import Draft.Core.ThroughColourMasks
public import Draft.Core.ThroughArm
public import Draft.Core.OverlapPalette
public import Draft.Core.ThetaFiveMasks

@[expose] public section

/-!
# The three kinds of through-pentagon boundary certificates

For a matching, test its colours on the six-site patch. Two exceptional
spoke patterns instead test two arcs on the five-site patch. A third
pattern uses the colours realized by the auxiliary source and sink.
-/

namespace Seven.Through.Colour
open LimbMasks SquareMasks NamedQuery
open PentagonUnion Theta

inductive Advice where
  | ordinary (arcs inequalities : List (Fin 6 × Fin 6))
  | rim (e f : Fin 5 × Fin 5)
  | fork

private instance {k : ℕ} (A : Finset (Fin k × Fin k)) : Decidable (Matched A) := by
  unfold Matched PairTable.Apart
  infer_instance

private instance {k : ℕ} (e f : Fin k × Fin k) : Decidable (PairTable.Apart e f) := by
  unfold PairTable.Apart
  infer_instance

def LegalD (d r : List (Fin 6 × Fin 6)) : Prop := Matched (d.toFinset ∪ r.toFinset) ∧
  d.toFinset.card ≤ 3 ∧ r.toFinset.card < 6 ∧ ∀ e ∈ d.toFinset, Usable e

instance (d r : List (Fin 6 × Fin 6)) : Decidable (LegalD d r) := by unfold LegalD; infer_instance

def allArcs {k : ℕ} (t : BoundaryMasks (Fin k)) : List (Fin k × Fin k) → ℕ
  | [] => t.full
  | e :: ds => t.arc e.1 e.2 &&& allArcs t ds

theorem allArcs_bit {k n : ℕ} {t : BoundaryMasks (Fin k)} {b} (good : t.Encodes n b)
    (ds : List (Fin k × Fin k)) : (allArcs t ds).testBit n = true ↔ ∀ e ∈ ds, paley (b e.1) (b e.2) := by
  induction ds with
  | nil => simp [allArcs,good.full]
  | cons e l ih => simp [allArcs,Nat.testBit_and,good.arc,ih]

def demand (d r : List (Fin 6 × Fin 6)) :=
  allArcs Overlap.palette.table d &&& Overlap.palette.table.ineqMask r

def pairDemand (e f : Fin 5 × Fin 5) := FiveMasks.masks.arc e.1 e.2 &&& FiveMasks.masks.arc f.1 f.2

def forkDemand := Overlap.palette.table.arc 1 0 &&& any7 fun x =>
  Overlap.col 2 (near true x) &&& (Overlap.col 3 (near true x) &&&
    any7 fun y => guarded ((near true x).testBit y.val) (Overlap.col 4 (near false y) &&& Overlap.col 5 (near false y)))

def checked (lib : Library) (s : Signs) : Advice → Bool
  | .ordinary d r => decide (LegalD d r) && (demand d r &&& six lib s == demand d r)
  | .rim e f => decide (Matched {e,f} ∧ PairTable.Apart e f) && (pairDemand e f &&& five lib s == pairDemand e f)
  | .fork => forkDemand &&& six lib s == forkDemand

theorem legal_pair {lib : Library} {s : Signs} {e f : Fin 5 × Fin 5}
    (proof : checked lib s (.rim e f) = true) : Matched {e,f} ∧ PairTable.Apart e f :=
  of_decide_eq_true (Bool.and_eq_true_iff.1 proof).1

private theorem six_idx {b : Fin 6 → C} (z : b 0 = 0) :
    Overlap.index b = (b 1).val*2401+(tailIdx (sixTail b)).val := by
  simp [Overlap.index,Slice.enc,Slice.size,Overlap.radix,Overlap.digit,z,tailIdx,sixTail,pairFin,pair]
  ring

private theorem five_idx {b : Fin 5 → C} (z : b 0 = 0) :
    FiveMasks.idx b = (tailIdx (fiveTail b)).val := FiveMasks.idx_eq z

private theorem coded {b : Fin 6 → C} (z : b 0 = 0) : Overlap.palette.table.Encodes (Overlap.index b) b := by
  rw [Overlap.palette.eq_table]
  exact Overlap.encodes z

private theorem fork_bit {b : Fin 6 → C} (z : b 0 = 0) (h : ForkLabels b) :
    forkDemand.testBit (Overlap.index b) = true := by
  obtain ⟨mark,x,y,xp,xq,xy,ry,ty⟩ := h
  simp only [forkDemand,Nat.testBit_and,Bool.and_eq_true,any7_bit,guarded_bit,Overlap.col_bit z,near_bit,
    incident_true,incident_false]
  exact ⟨((coded z).arc 1 0).2 mark,x,xp,xq,y,xy,ry,ty⟩

theorem SixFit.shift {s : Signs} {a x} {b : Fin 6 → C} (h : SixFit s a x b) (k : C) :
    SixFit s (fun i => a i+k) (x+k) (fun i => b i+k) :=
  ⟨h.1.shift k,(incident_translate true ..).2 h.2.1,(incident_translate true ..).2 h.2.2.1,
    (incident_translate ..).2 h.2.2.2⟩

theorem FiveFit.shift {s : Signs} {a} {b : Fin 5 → C} (h : FiveFit s a b) (k : C) :
    FiveFit s (fun i => a i+k) (fun i => b i+k) :=
  ⟨h.1.shift k,(incident_translate ..).2 h.2⟩

private theorem six_normalize {lib : Library} {s : Signs} {b : Fin 6 → C} {spectrum : ℕ}
    (cover : spectrum &&& six lib s = spectrum) (hit : spectrum.testBit (Overlap.index (fun i => b i + -b 0)) = true) :
    ∃ a x, SixFit s a x b := by
  let c (i : Fin 6) := b i + -b 0
  have zero : c 0 = 0 := add_neg_cancel _
  have member := BoundaryMasks.bit_of_cover cover hit
  change (six lib s).testBit (Overlap.index c) = true at member
  rw [six_idx zero] at member
  obtain ⟨a,x,fit⟩ := six_ext zero member
  exact ⟨_,_,by simpa [c,add_assoc] using fit.shift (b 0)⟩

theorem ordinary_ext {lib : Library} {s : Signs} {b : Fin 6 → C} {d r : List (Fin 6 × Fin 6)}
    (ok : checked lib s (.ordinary d r) = true)
    (arcs : ∀ e ∈ d.toFinset, paley (b e.1) (b e.2)) (diff : ∀ e ∈ r.toFinset, b e.1 ≠ b e.2) :
    ∃ a x, SixFit s a x b := by
  have allowed := beq_iff_eq.1 (Bool.and_eq_true_iff.1 ok).2
  apply six_normalize allowed
  let c (i : Fin 6) := b i + -b 0
  have zero : c 0 = 0 := add_neg_cancel _
  change (demand d r).testBit (Overlap.index c) = true
  rw [demand,Nat.testBit_and,Bool.and_eq_true,allArcs_bit (coded zero),BoundaryMasks.ineq_bit (coded zero)]
  exact ⟨fun e he => (incident_translate true ..).2 (arcs e (List.mem_toFinset.2 he)),
    fun e he eq => diff e (List.mem_toFinset.2 he) (add_right_cancel eq)⟩

theorem fork_ext {lib : Library} {s : Signs} {b : Fin 6 → C} (ok : checked lib s .fork = true)
    (colours : ForkLabels b) : ∃ a x, SixFit s a x b := by
  apply six_normalize (beq_iff_eq.1 ok)
  have move {u v : C} (arc : paley u v) := (incident_translate true u v (-b 0)).2 arc
  obtain ⟨rp,x,y,xp,xq,xy,uy,vy⟩ := colours
  exact fork_bit (add_neg_cancel _) ⟨move rp,x + -b 0,y + -b 0,move xp,move xq,move xy,move uy,move vy⟩

theorem rim_ext {lib : Library} {s : Signs} {b : Fin 5 → C} {e f : Fin 5 × Fin 5}
    (ok : checked lib s (.rim e f) = true) (he : paley (b e.1) (b e.2)) (hf : paley (b f.1) (b f.2)) :
    ∃ a, FiveFit s a b := by
  let c (i : Fin 5) := b i + -b 0
  have zero : c 0 = 0 := add_neg_cancel _
  have good := FiveMasks.encodes zero
  have allowed := beq_iff_eq.1 (Bool.and_eq_true_iff.1 ok).2
  have member : (pairDemand e f).testBit (FiveMasks.idx c) = true := by
    rw [pairDemand,Nat.testBit_and,Bool.and_eq_true,good.arc,good.arc]
    exact ⟨(incident_translate true ..).2 he,(incident_translate true ..).2 hf⟩
  have hit := BoundaryMasks.bit_of_cover allowed member
  rw [five_idx zero] at hit
  obtain ⟨a,fit⟩ := five_ext zero hit
  exact ⟨_,by simpa [c,add_assoc] using fit.shift (b 0)⟩

end Seven.Through.Colour
