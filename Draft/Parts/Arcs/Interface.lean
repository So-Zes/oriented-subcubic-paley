module

public import Draft.Parts.Arcs.Relations
public import Draft.Parts.Arcs.Short
public import Draft.Parts.Arcs.ObsTransport
public import Draft.Parts.Arcs.Collapse

@[expose] public section

/-!
# Interface of the arc-set library

Import this file to get all proved modules of `Parts/Arcs`:

* `Calc`: `nbs`, `inside`; rules for `Nb`, `supp`, `deg`, `del`, `cut`; `deg_del`, `card_supp_del_lt`, `sum_deg`,
  `cubic_cut`, `cubic_even`, `cut_submodular`, `cut_insert`, `cut_singleton`, `card_cut_eq_sum`, `Girth5.mono`.
* `Vertex`: `SArc`, `dir`, `Star A v a b c` (three named neighbours), `exists_star₁`, `exists_star₂`,
  `star_of_three`, `exists_minority`, `Star.blocks_iff`, `Star.not_blocks_iff`, `blocks_unique`.
* `Labels`: decidable `paley`, `exists_common'`, `exists_between'`, `exists_mid_iff`, `Aut`, `exists_aut`,
  `exists_aut_pair` (Q4), `paley_neg`.
* `Patch`: `QMap.patch`, `maps_patch`, `QMap.glue`, `Maps.union_vertex`, `maps_of_bridge`, `maps_of_two_cut`,
  `QMap.extend`, `QMap.extend_same`, `QMap.extend_blocks`, `Patch`, `Patch.maps`, `Patch.maps_table`,
  `patch_of_stars`.
* `Transport`: `ren`, `rev` and the transport of all notions; `maps_rev`, `maps_ren_iff`, `C4C.ren`, `C4C.rev`.
* `ObsTransport`: `Forces.ren`, `Obstruction.ren`, `Forces.rev`, `Obstruction.rev`, `Forces.ne`.
* `Sparse`: `maps_of_sparse`, `C4C.maps_del` (Lemma 4.1, unconditional), `C4C.maps_inside`.
* `Relations`: `arcsRel`, `arcsNat`, `deg_arcsRel`, `card_cut_arcsRel`, `maps_arcsNat`,
  `threeConnected_of_edgeConnected`, `cut_nonempty_of_connected`, `no_triangle_arcsRel`, `no_k23_arcsRel`.
* `Collapse`: `collapse A X z s` (contract X to z), `nb_collapse`, `oriented_collapse`, `deg_collapse_new`,
  `deg_collapse_eq`, `supp_collapse`, `card_supp_collapse`, `card_cut_collapse` (cuts of the contraction).
* `Short`: `HasShort`, `Robust`, `Three`, `Girth5.not_short`, `Robust.erase`, `Robust.erase₂`, checks `shortB`,
  `robustB`, `threeB`.

Statements announced here and proved in `Chains` (`obstructionInner`, `obstructionRobust`, `obstructionCut`):
-/
namespace Seven

section Defs
variable {V : Type*} [DecidableEq V]

/-- the 4-cycle a b a' b' (as adjacencies) -/
def Cyc4 (A : Finset (V × V)) (a a' b b' : V) : Prop := Nb A a b ∧ Nb A a' b ∧ Nb A a b' ∧ Nb A a' b'

/-- a vertex with two different neighbours on a 4-cycle which avoids it -/
def OnCyc (A : Finset (V × V)) (v : V) : Prop :=
  ∃ a a' b b', a ≠ a' ∧ b ≠ b' ∧ b ≠ v ∧ b' ≠ v ∧ Nb A v a ∧ Nb A v a' ∧ Cyc4 A a a' b b'

end Defs

namespace Stmt

/-- every vertex of a member of the list has three neighbours, or it is the middle vertex of a β end: its two
neighbours lie on a 4-cycle of the member which avoids it -/
def ObstructionInner : Prop := ∀ {V : Type} [DecidableEq V] (S : Finset (V × V)), Obstruction S →
  ∀ v ∈ supp S, Three S v ∨ OnCyc S v

/-- a member of the list has a short cycle after the deletion of any one arc -/
def ObstructionRobust : Prop := ∀ {V : Type} [DecidableEq V] (S : Finset (V × V)), Obstruction S → Robust S

/-- a member of the list inside a subcubic graph is attached by at most two arcs -/
def ObstructionCut : Prop := ∀ {V : Type} [DecidableEq V] (S A : Finset (V × V)), Obstruction S → S ⊆ A →
  Subcubic A → Oriented A → (cut A (supp S)).card ≤ 2

end Stmt
end Seven
