module

public import Draft.Core.GateBitSemantics
public import Draft.Core.GateRequestIndex
public import Draft.Core.GateBoxes

@[expose] public section

/-!
# Attaching a numerical rectangle row to its numbered gate rules

Each local mask supplies exactly the rule with the same cell and slot
number. Unmarked core edges are read directly from the packed central
colouring. A fixed-direction row can retain its own exceptional digits.
-/

namespace Seven.GateBits

open GateTable

def portRules (j : ℕ) : List Cell → List Rule
  | [] => []
  | h::t => .port h.kind h.left h.right j :: portRules (j+1) t

def rules (edges : List (ℕ × ℕ)) (cells : List Cell) : List Rule :=
  edges.map (fun e => .direct e.1 e.2) ++ portRules 0 cells

theorem read_port_rules {O : Outside} {c : ℕ → Fin 7} {j : ℕ} {cells : List Cell}
    (good : fits O c j cells) : ∀ r ∈ portRules j cells, r.Fits c O := by
  induction cells generalizing j with
  | nil => simp [portRules]
  | cons a t ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | mem
    · exact good.1
    · exact ih good.2 r mem

theorem numerical_rules {signs : Option ℕ} {edges : List (ℕ×ℕ)} {cells : List Cell} {ws bad : List ℕ}
    {rs : List Rule} (listed : ∀ r ∈ rs, r ∈ rules edges cells)
    (table : covering signs edges cells ws ||| errors bad=full signs cells)
    (O : Outside) (zero : O.first 0=0) (sync : aligned signs O 0 cells) (clear : index signs O 0 cells ∉ bad) :
    ∃ c : ℕ → Fin 7, ∀ r ∈ rs, r.Fits c O := by
  obtain ⟨c,old,ports⟩ := read table O zero sync clear
  refine ⟨c,?_⟩
  intro r hr
  rcases List.mem_append.1 (listed r hr) with orig | cell
  · obtain ⟨e,he,rfl⟩ := List.mem_map.1 orig
    exact old _ he
  · exact read_port_rules ports r cell

theorem aligned_none (O : Outside) (j : ℕ) (cells : List Cell) : aligned none O j cells := by
  induction cells generalizing j with
  | nil => trivial
  | cons a t ih => exact ⟨fun _ h => by contradiction,ih _⟩

theorem unconditional {edges : List (ℕ×ℕ)} {cells : List Cell} {ws : List ℕ} {ks : List Kind} {rs : List Rule}
    (listed : ∀ r ∈ rs, r ∈ rules edges cells)
    (table : covering none edges cells ws ||| errors []=full none cells) : Covers ks rs [] := by
  intro O zero _
  exact numerical_rules listed table O zero (aligned_none O _ cells) (by simp)

theorem fetch_local {signs : Option ℕ} (O : Outside) (zero : O.first 0=0) (j : ℕ) (cs : List Cell)
    (i : ℕ) (hi : i < cs.length) : fetch (bases signs j cs) (index signs O j cs) i=cs[i].digit signs O (j+i) := by
  induction cs generalizing j i with
  | nil => simp at hi
  | cons h t ih =>
    have leftover := index_lt signs O (j+1) t zero
    cases i with
    | zero =>
      change (_ * _ + _) / Slice.size (bases signs (j+1) t)=_
      rw [Nat.mul_comm (h.digit signs O j),Nat.mul_add_div (by omega),Nat.div_eq_of_lt leftover,Nat.add_zero]
      rfl
    | succ i =>
      change fetch _ ((_ * _ + _) % Slice.size (bases signs (j+1) t)) i=_
      rw [Nat.mul_add_mod_of_lt leftover,ih (j+1) i (by simpa using hi)]
      simp only [List.getElem_cons_succ,show j+1+i=j+(i+1) by omega]

end Seven.GateBits
