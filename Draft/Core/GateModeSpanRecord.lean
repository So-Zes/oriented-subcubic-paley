module

public import Draft.Core.GateFrameRecord
public import Draft.Core.GateBlockSpan

@[expose] public section

/-!
# Complete numerical spans of unrestricted elementary gates

Each row covers every digit assignment up to the size of its prefix.
Its numerical layout lists direct edges first and numbers the boundary
ports consecutively. A directed-rule comparison relates these two orders.
-/

namespace Seven.GateSheet

open GateBits

def mirrorKind : GateTable.Kind → GateMirror.Kind
  | .tip => .tip
  | .mark => .mark
  | .run => .run

def spanPorts (j : Nat) : List Cell → List GateMirror.Rule
  | [] => []
  | c :: cs => .port (mirrorKind c.kind) c.left c.right j :: spanPorts (j+1) cs

def spanRules (layout : Layout) : List GateMirror.Rule :=
  layout.direct.map (fun e => .direct e.1 e.2) ++ spanPorts 0 layout.cells

/-- The exact extent of a signed row in its own mixed radix. -/
def FullSpan (m : PrintModel) (r : ModeRow) : Prop :=
  let cs := (m.layout r.code).cells
  r.Span m 0 (Slice.size ((bases none 0 cs).take r.cut))

/-- A list of checked spans, kept in the same order as the printed mode rows. -/
def SpanList (m : PrintModel) : List ModeRow → Prop
  | [] => True
  | r :: rs => FullSpan m r ∧ SpanList m rs

theorem SpanList.get {m : PrintModel} {rows : List ModeRow} (h : SpanList m rows) :
    ∀ r ∈ rows, FullSpan m r := by
  induction rows with
  | nil => simp
  | cons a tail ih =>
    intro r member
    rcases List.mem_cons.1 member with rfl | rest
    · exact h.1
    · exact ih h.2 r rest

def spanMatches (m : PrintModel) (r : ModeRow) : Bool :=
  let layout := m.layout r.code
  decide (r.bad = []) && (decide (r.cut ≤ layout.cells.length) &&
    (stencil m r.code).rules.all (fun e => decide (e ∈ spanRules layout)))

def Unrestricted (m : PrintModel) (w : Nat) : Prop :=
  ∃ r : ModeRow, r.code = w ∧ spanMatches m r = true ∧ FullSpan m r

/-- A page of complete numerical spans supplies precisely its listed words. -/
theorem unrestricted_of_spans {m : PrintModel} {rows : List ModeRow}
    (matchAll : rows.all (spanMatches m) = true) (spans : SpanList m rows)
    {w : Nat} (member : w ∈ rows.map ModeRow.code) : Unrestricted m w := by
  obtain ⟨r,hr,eq⟩ := List.mem_map.1 member
  exact ⟨r,eq,List.all_eq_true.1 matchAll r hr,spans.get r hr⟩

end Seven.GateSheet
