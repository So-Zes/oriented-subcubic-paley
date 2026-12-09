module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateSparsePlan
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_00

@[expose] public section

/-! # A five-contact fork and two one-run forks obtained from published tetrahedra -/

namespace Seven.GateCore.PublishedTetraForks

open GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem oneRun : Covers (packedStencil 0 365).kinds (packedStencil 0 365).rules GateG1.B5 :=
  cover_of_table (packedStencil 0 365).tagged
    (RefereeRows.table (P:=packedStencil 0 365) (M:=GateG1.P5) (words:=GateG1.W5)
      (by decide +kernel) (by decide +kernel) GateG1.T5)

def alphaBad := [535597,777178,931586,2089955,2225153,2495549]

def gammaBad := [3236058,3237234,3510066,3512026,3647070,3649422]

private def gammaTip : Suppression :=
  ⟨0,4,1,0,⟨[2,1,0,3,0],[3,1,0,5,4,2],[2,1,5,0,4,3]⟩⟩

/-- All five effective contacts are ordinary. -/
theorem ordinary_cover : Covers (packedStencil 2 121).kinds (packedStencil 2 121).rules [] := by
  have complete : Covers (packedStencil 0 364).kinds (packedStencil 0 364).rules GateG1.B0 :=
    cover_of_table (packedStencil 0 364).tagged
      (RefereeRows.table (P:=packedStencil 0 364) (M:=GateG1.P0) (words:=GateG1.W0)
        (by decide +kernel) (by decide +kernel) GateG1.T0)
  apply gammaTip.covers (src:=(packedStencil 0 364).rules) (ks:=(packedStencil 0 364).kinds)
    (by decide +kernel) complete
  intro w hw
  exact (List.not_mem_nil hw).elim

theorem ordinary : (packedStencil 2 121).NamedBank := Stencil.NamedBank.empty ordinary_cover

theorem alpha_cover : Covers (packedStencil 1 202).kinds (packedStencil 1 202).rules alphaBad := by
  let a : Suppression := ⟨2,4,3,0,⟨[0,1,3,2,0],[5,2,1,4,3,0],[5,2,1,4,3,0]⟩⟩
  apply a.covers (src:=(packedStencil 0 365).rules) (ks:=(packedStencil 0 365).kinds) (by decide +kernel) oneRun
  intro w member
  exact imagesHit_mem (f:=a.order.wordBack (packedStencil 0 365).kinds (packedStencil 1 202).kinds)
    (addresses:=#[0,5,1,4,2,3]) (by decide +kernel) w member

theorem alpha : (packedStencil 1 202).NamedBank :=
  SparsePlan.bank_fixed alpha_cover 203 (by decide +kernel) (by decide +kernel)

theorem gamma_cover : Covers (packedStencil 2 124).kinds (packedStencil 2 124).rules gammaBad := by
  apply gammaTip.covers (src:=(packedStencil 0 365).rules) (ks:=(packedStencil 0 365).kinds) (by decide +kernel) oneRun
  intro w member
  exact imagesHit_mem (f:=gammaTip.order.wordBack (packedStencil 0 365).kinds (packedStencil 2 124).kinds)
    (addresses:=#[0,1,2,3,4,5]) (by decide +kernel) w member

theorem gamma : (packedStencil 2 124).NamedBank :=
  SparsePlan.bank_fixed gamma_cover 101 (by decide +kernel) (by decide +kernel)

end Seven.GateCore.PublishedTetraForks
