module

public import Draft.Core.GateSparsePlan
public import Draft.Core.GatePointBits

@[expose] public section

/-! # Relating the small arithmetic point chart to physical indexed requests -/

namespace Seven.GateTable.SparsePlan

open PointBits NamedQuery

def portDigit (ks : List Kind) : Port → Digit
  | .first j => if j=0 then .zero else if ks[j]?=some .run then .high j else .low j
  | .last j => .low j

theorem portDigit_read (ks : List Kind) (w : ℕ) (p : Port) :
    (portDigit ks p).read (radices ks) w=p.read ks w := by
  cases p with
  | first j =>
    by_cases zero : j=0
    · simp [portDigit,zero,Digit.read,Port.read]
    · by_cases run : ks[j]?=some .run <;> simp [portDigit,zero,run,Digit.read,Port.read]
  | last => rfl

def raw {ks : List Kind} : Request ks → Action
  | .empty => .empty
  | .ask a b true => .directed (portDigit ks a.port) (portDigit ks b.port)
  | .ask a b false => .different (portDigit ks a.port) (portDigit ks b.port)

theorem raw_denied {ks : List Kind} (q : Request ks) (w : ℕ) :
    (raw q).denies (radices ks) w=denied w q := by
  cases q with
  | empty => rfl
  | ask a b d => cases d <;> simp only [raw,Action.denies,denied,portDigit_read,reading]

def chart (ks : List Kind) (codes : Array ℕ) : Chart :=
  ⟨ks,radices ks,codes.map fun n => raw (decode ks n)⟩

private theorem chart_at (ks : List Kind) (codes : Array ℕ) (i : ℕ) :
    (chart ks codes).action[i]! = raw (decode ks codes[i]!) := by
  let acts := (chart ks codes).action
  change acts[i]! = raw (decode ks codes[i]!)
  by_cases hi : i < codes.size
  · have bound : i < acts.size := by simpa [acts,chart] using hi
    rw [getElem!_pos acts i bound,getElem!_pos codes i hi]
    exact Array.getElem_map ..
  · have bound : ¬ i < acts.size := by simpa [acts,chart] using hi
    rw [getElem!_neg acts i bound,getElem!_neg codes i hi]
    rfl

theorem points_of_chart {ks : List Kind} {codes : Array ℕ} {bad : List ℕ}
    (checked : (chart ks codes).checked bad=true) : points ks codes bad=true := by
  apply List.all_eq_true.2
  intro w hw
  have atWord := List.all_eq_true.1 checked w hw
  change ((chart ks codes).action[wordKey ks w]!).denies (radices ks) w=true at atWord
  rw [chart_at,raw_denied] at atWord
  exact atWord

theorem bank_of_chart {P : Stencil} {bad : List ℕ} (cover : Covers P.kinds P.rules bad) (codes : Array ℕ)
    (data : Chart) (same : chart P.kinds codes=data) (valid : sound P codes=true)
    (table : data.checked bad=true) : P.NamedBank :=
  bank cover codes valid (points_of_chart (same.symm ▸ table))

/-- At the remaining directions of a name-dependent stencil, the same numerical
chart supplies the single request for the full exceptional set. -/
theorem regular_request {P : Stencil} {rare bad enabled : List ℕ} {s : ℕ}
    (codes : Array ℕ) (data : Chart) (same : chart P.kinds codes=data) (valid : sound P codes=true)
    (listed : regularWords P.kinds rare bad=enabled) (points : data.checked enabled=true)
    (outside : key P.kinds s.testBit ∉ rare) :
    (∃ w ∈ bad, signatureFits P.kinds s w=true) → SingleRequest P bad s :=
  request_on codes valid (points_of_chart (same.symm ▸ points))
    (fun _ hw fits => listed ▸ mem_regular outside hw fits)

end Seven.GateTable.SparsePlan
