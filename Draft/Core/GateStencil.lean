module

public import Draft.Core.GateReading
public import Draft.Core.GateSkeleton

@[expose] public section

/-!
# Giving each boundary slot of a small gate an index

The ordering is the list of degree-two vertices followed by the non-direct
model arcs in their printed order. A run has one mixed-radix slot with two
outer names. Direct arcs need no digit.
-/

namespace Seven.GateTable

open Finset

inductive Source where
  | tip (z : ℕ)
  | moved (e : ℕ × ℕ)
deriving DecidableEq

structure Stencil where
  tips : List ℕ
  edges : List (ℕ × ℕ)
  state : ℕ × ℕ → Mode

namespace Stencil

def ports (P : Stencil) : List Source :=
  P.tips.map Source.tip ++ (P.edges.filter fun e => P.state e != .direct).map Source.moved

def addr (P : Stencil) (p : Source) := P.ports.idxOf p

def kind (P : Stencil) : Source → Kind
  | .tip _ => .tip
  | .moved e => if P.state e = .run then .run else .mark

def kinds (P : Stencil) := P.ports.map P.kind

def tipRule (P : Stencil) (z : ℕ) : Rule := .port .tip z z (P.addr (.tip z))

def edgeRule (P : Stencil) (e : ℕ × ℕ) : Rule :=
  match P.state e with
  | .direct => .direct e.1 e.2
  | .mark => .port .mark e.1 e.2 (P.addr (.moved e))
  | .run => .port .run e.1 e.2 (P.addr (.moved e))

def rules (P : Stencil) := P.tips.map P.tipRule ++ P.edges.map P.edgeRule

theorem fetch_port {P : Stencil} {p : Source} (h : p ∈ P.ports) : P.ports[P.addr p]? = some p := by
  have idx : P.ports.idxOf p < P.ports.length := List.idxOf_lt_length_of_mem h
  exact List.getElem?_eq_some_iff.2 ⟨idx,List.getElem_idxOf idx⟩

theorem tip_port (P : Stencil) {z : ℕ} (h : z ∈ P.tips) : Source.tip z ∈ P.ports := by
  simp [ports,h]

theorem moved_port (P : Stencil) {e : ℕ × ℕ} (h : e ∈ P.edges) (used : P.state e ≠ .direct) :
    Source.moved e ∈ P.ports := by simp [ports,h,used]

theorem tagged (P : Stencil) : P.rules.all (Rule.tagged P.kinds) = true := by
  apply List.all_eq_true.2
  intro r hr
  rcases List.mem_append.1 hr with tip | path
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.1 tip
    have read := fetch_port (P.tip_port hz)
    simp [tipRule,Rule.tagged,kinds,List.getElem?_map,read,kind]
  · obtain ⟨e,he,rfl⟩ := List.mem_map.1 path
    cases state : P.state e with
    | direct => simp [edgeRule,Rule.tagged,state]
    | mark =>
      have read := fetch_port (P.moved_port he (by simp [state]))
      simp [edgeRule,Rule.tagged,kinds,List.getElem?_map,read,kind,state]
    | run =>
      have read := fetch_port (P.moved_port he (by simp [state]))
      simp [edgeRule,Rule.tagged,kinds,List.getElem?_map,read,kind,state]

/-- The preimage of a model vertex is only used on the printed support. -/
noncomputable def inverse (P : Stencil) (φ : ℕ → ℕ) (v : ℕ) : ℕ := by
  classical
  exact if h : ∃ z ∈ supp P.edges.toFinset, φ z=v then h.choose else 0

theorem inverse_at (P : Stencil) (φ : ℕ → ℕ) (inj : Set.InjOn φ ↑(supp P.edges.toFinset))
    {z : ℕ} (hz : z ∈ supp P.edges.toFinset) : P.inverse φ (φ z)=z := by
  have h : ∃ k ∈ supp P.edges.toFinset, φ k=φ z := ⟨z,hz,rfl⟩
  simpa only [inverse,dite_eq_left h] using inj h.choose_spec.1 hz h.choose_spec.2

/-- Associate both physical names and the actual sign with a slot. -/
structure Contact where
  first : ℕ
  last : ℕ
  toward : Bool

noncomputable def names (P : Stencil) (φ : ℕ → ℕ) (slots : Source → Contact) : Names := by
  classical
  let val (j : ℕ) := slots (P.ports.getD j (.tip 0))
  exact ⟨P.inverse φ,fun j => (val j).first,fun j => (val j).last,fun j => (val j).toward⟩

theorem named_slot (P : Stencil) (φ : ℕ → ℕ) (slots : Source → Contact) {s : Source} (hs : s ∈ P.ports) :
    let N := P.names φ slots
    N.first (P.addr s)=(slots s).first ∧ N.last (P.addr s)=(slots s).last ∧ N.toward (P.addr s)=(slots s).toward := by
  simp [names,List.getD_eq_getElem?_getD,fetch_port hs]

end Stencil
end Seven.GateTable
