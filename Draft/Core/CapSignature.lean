module

public import Draft.Core.CapGateMoves

@[expose] public section

/-! # Six actual labelled replacements form a tight row of the end table

The dummy sixth slot of an alpha end is direct. All other widths and
orientations are computed on the actual cap, after its hubs have been
normalized so that the closing arc or path points forward.
-/

namespace Seven.EndGate

open Finset

def kind (long : Bool) : Kind := if long then .beta else .alpha

def clip (long : Bool) (w : Fin 6 → Fin 3) (i : Fin 6) : Fin 3 :=
  if Bounded.Cap.activeIndex long i then w i else 0

private theorem cost_check : ∀ (long : Bool) (a b c d e f : Fin 3),
    let w := ![a,b,c,d,e,f]
    Theta.Compatible (1+a.val+b.val) (1+c.val+d.val) (Theta.lastLength long e f) →
    (CapFrame.rowRuns long w).card≤1 → CapFrame.rowCount long w+(CapFrame.rowRuns long w).card=3 →
      Tight (kind long) (clip long w) := by decide +kernel

theorem of_widths (long : Bool) (w : Fin 6 → Fin 3)
    (geo : Theta.Compatible (1+(w 0).val+(w 1).val) (1+(w 2).val+(w 3).val)
      (Theta.lastLength long (w 4) (w 5))) (runs : (CapFrame.rowRuns long w).card≤1)
    (count : CapFrame.rowCount long w+(CapFrame.rowRuns long w).card=3) : Tight (kind long) (clip long w) := by
  have eq : ![w 0,w 1,w 2,w 3,w 4,w 5]=w := by funext i; fin_cases i <;> rfl
  have row := cost_check long (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
  dsimp only at row
  rw [eq] at row
  exact row geo runs count

end Seven.EndGate

namespace Seven.Bounded.Cap

open Finset EndGate

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X)

noncomputable def signature (f : ℕ → Label) (back long : Bool) (g : Fin 5 → ℕ) (i : Fin 6) : Elem :=
  if activeIndex long i then F.label f (Prod.map g g (index back long i)) else .direct

theorem signature_cost {i : InducedClusters.Index F.graph} (f : ℕ → Label) (back long : Bool)
    (g : Fin 5 → ℕ) (inj : Function.Injective g) (sub : ren g (.square back false long : Cap).arcs ⊆ InducedClusters.cluster i)
    (o : Oriented G) (d : Subcubic G) (legal : Oriented F.graph) (girth : Girth5 G) :
    (fun j => (signature F f back long g j).cost) = clip long (((Cap.square back false long).frame g inj).cost o legal) := by
  funext j
  by_cases active : activeIndex long j
  · rw [signature,ite_eq_left active,clip,ite_eq_left active,F.label_width]
    let e := Prod.map g g (index back long j)
    have key : e ∈ InducedClusters.cluster i := sub (map_mem_ren (index_mem active))
    have actual := F.width_owner o legal girth (InducedClusters.subset i key) (endpoint_order back long g inj j)
      (fun m hm t ht one two => F.unique_cluster_move hm ht (one.trans two.symm) o d legal (one.symm ▸ key))
    exact actual.symm
  · simp [signature,clip,active,Elem.cost]

theorem signature_tight {i : InducedClusters.Index F.graph} (f : ℕ → Label) (back long : Bool) (g : Fin 5 → ℕ)
    (inj : Function.Injective g) (sub : ren g (.square back false long : Cap).arcs ⊆ InducedClusters.cluster i)
    (o : Oriented G) (d : Subcubic G) (legal : Oriented F.graph) (deg : Subcubic F.graph) (girth : Girth5 G)
    (sep : NoSharedPentagon G) (keep : LegMove → Bool)
    (ports : SquareChain.Attached (InducedClusters.cluster i) (ren g (.square back false long : Cap).arcs) (g 2) (g 3))
    (test : F.PinTest keep (InducedClusters.cluster i) (ren g (.square back false long : Cap).arcs))
    (one : (F.runOn (ren g (.square back false long : Cap).arcs)).card ≤ 1)
    (tight : (F.effectiveOn keep (InducedClusters.cluster i) (ren g (.square back false long : Cap).arcs)).card+
      (F.runOn (ren g (.square back false long : Cap).arcs)).card=3) :
    Tight (kind long) (fun j => (signature F f back long g j).cost) := by
  rw [signature_cost F f back long g inj sub o d legal girth]
  let T := (Cap.square back false long).frame g inj
  have geometry := T.compatible (sub.trans (InducedClusters.subset i)) o legal girth sep
  obtain ⟨runs,marks⟩ := T.tight_row sub (InducedClusters.subset i) o (deg.mono (InducedClusters.subset i))
    legal girth sep ports keep test one tight
  exact of_widths long (T.cost o legal) geometry (runs.le.trans one) marks

end Seven.Bounded.Cap
