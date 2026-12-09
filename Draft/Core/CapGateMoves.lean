module

public import Draft.Core.CapMoveKeys
public import Draft.Core.MoveGate
public import Draft.Core.ClusterFibres
public import Draft.Core.EndGateLabels

@[expose] public section

/-! # Labelling the direct, marked and run arcs of a cap

The numerical row reads only colours at the arm sites. At any colouring
agreeing there, its relation at a labelled shore arc is exactly the
physical gate-piece relation, including the reversed shore orientation.
-/

namespace Seven

open Finset EndGate

namespace LegMove

def label (G : ArcPin.ArcSet) (f : ℕ → EndGate.Label) (m : LegMove) : EndGate.Elem :=
  if m.first=m.last then .mark (dir G m.first m.firstSite) (f m.firstSite) else .run (f m.firstSite) (f m.lastSite)

theorem label_fits {G : ArcPin.ArcSet} {f g : ℕ → EndGate.Label} (m : LegMove)
    (first : g m.firstSite=f m.firstSite) (last : g m.lastSite=f m.lastSite) :
    (m.label G f).Fits (g m.right) (g m.left) ↔ (m.gate G).Fits g := by
  by_cases single : m.first=m.last
  · simp [label,gate,single,EndGate.Elem.Fits,GatePiece.Fits,first]
  · simp [label,gate,single,EndGate.Elem.Fits,GatePiece.Fits,first,last]

end LegMove

namespace MoveFamily

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X)

noncomputable def label (f : ℕ → EndGate.Label) (e : ℕ × ℕ) : EndGate.Elem :=
  match F.owner e with | none => .direct | some m => m.label G f

noncomputable def piece (e : ℕ × ℕ) : GatePiece :=
  match F.owner e with | none => .direct e.1 e.2 | some m => m.gate G

theorem fits_piece {f g : ℕ → EndGate.Label} (keep : ∀ m ∈ F.moves, g m.firstSite=f m.firstSite ∧ g m.lastSite=f m.lastSite)
    (e : ℕ × ℕ) : (F.label f e).Fits (g e.1) (g e.2) ↔ (F.piece e).Fits g := by
  cases mark : F.owner e with
  | none => simp only [label,piece,mark]; rfl
  | some m =>
    obtain ⟨inF,key⟩ := F.owner_found mark
    simp only [label,piece,mark]
    rw [←key]
    exact m.label_fits (keep m inF).1 (keep m inF).2

theorem label_width (f : ℕ → EndGate.Label) (e : ℕ × ℕ) : (F.label f e).cost=armWidth (F.owner e) := by
  cases mark : F.owner e with
  | none => simp [label,mark,EndGate.Elem.cost,armWidth]
  | some m =>
    by_cases h : m.first=m.last <;> simp [label,mark,LegMove.label,EndGate.Elem.cost,armWidth,h]

theorem piece_direct {e : ℕ × ℕ} (girth : Girth5 G) (raw : e ∈ G) : F.piece e=.direct e.1 e.2 := by
  cases mark : F.owner e with
  | none => simp [piece,mark]
  | some m =>
    obtain ⟨hm,key⟩ := F.owner_found mark
    have original : m.old ∈ G := key.symm ▸ raw
    exact False.elim ((F.valid m hm).remote girth (Nb.of_mem' original))

theorem piece_move {m : LegMove} (hm : m ∈ F.moves) (o : Oriented G) (d : Subcubic G) (legal : Oriented F.graph)
    {i : InducedClusters.Index F.graph} (inCluster : m.old ∈ InducedClusters.cluster i) : F.piece m.old=m.gate G := by
  cases mark : F.owner m.old with
  | none => exact False.elim (F.owner_empty mark m hm rfl)
  | some t =>
    obtain ⟨ht,key⟩ := F.owner_found mark
    have same := F.unique_cluster_move hm ht key.symm o d legal inCluster
    rw [piece,mark]
    exact congrArg (fun move : LegMove => move.gate G) same.symm

end MoveFamily
end Seven
