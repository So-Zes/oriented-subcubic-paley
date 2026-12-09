module

public import Draft.Core.GateRowsData.cubeModeSpans0
public import Draft.Core.GateRowsData.cubeModeSpans1
public import Draft.Core.GateRowsData.cubeModeSpans2
public import Draft.Core.GateRowsData.cubeModeSpans3
public import Draft.Core.GateRowsData.cubeModeSpans4
public import Draft.Core.GateRowsData.cubeModeSpans5
public import Draft.Core.GateRowsData.cubeModeSpans6
public import Draft.Core.GateRowsData.cubeModeSpans7
public import Draft.Core.GateRowsData.cubeModeSpans8
public import Draft.Core.GateRowsData.cubeModeSpans9
public import Draft.Core.GateRowsData.cubeModeSpans10
public import Draft.Core.GateRowsData.cubeModeSpans11
public import Draft.Core.GateRowsData.cubeModeSpans12
public import Draft.Core.GateRowsData.cubeModeSpans13
public import Draft.Core.GateRowsData.cubeModeSpans14
public import Draft.Core.GateRowsData.cubeModeSpans15
public import Draft.Core.GateRowsData.cubeModeSpans16
public import Draft.Core.GateRowsData.cubeModeSpans17
public import Draft.Core.GateRowsData.cubeModeSpans18
public import Draft.Core.GateRowsData.cubeModeSpans19
public import Draft.Core.GateRowsData.cubeModeSpans20
public import Draft.Core.GateRowsData.cubeModeSpans21
public import Draft.Core.GateRowsData.cubeModeSpans22
public import Draft.Core.GateRowsData.cubeModeSpans23

@[expose] public section

/-! # All unrestricted numerical charts of one elementary obstruction -/

namespace Seven.GateBits.cubeModeTable

open GateSheet

def codes := ((((cubeModeSpans0.codes ++ (cubeModeSpans1.codes ++ cubeModeSpans2.codes)) ++ (cubeModeSpans3.codes ++ (cubeModeSpans4.codes ++ cubeModeSpans5.codes))) ++ ((cubeModeSpans6.codes ++ (cubeModeSpans7.codes ++ cubeModeSpans8.codes)) ++ (cubeModeSpans9.codes ++ (cubeModeSpans10.codes ++ cubeModeSpans11.codes)))) ++ (((cubeModeSpans12.codes ++ (cubeModeSpans13.codes ++ cubeModeSpans14.codes)) ++ (cubeModeSpans15.codes ++ (cubeModeSpans16.codes ++ cubeModeSpans17.codes))) ++ ((cubeModeSpans18.codes ++ (cubeModeSpans19.codes ++ cubeModeSpans20.codes)) ++ (cubeModeSpans21.codes ++ (cubeModeSpans22.codes ++ cubeModeSpans23.codes)))))

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w := by
  simp only [codes, List.forall_mem_append]
  exact ⟨⟨⟨⟨cubeModeSpans0.complete, ⟨cubeModeSpans1.complete, cubeModeSpans2.complete⟩⟩, ⟨cubeModeSpans3.complete, ⟨cubeModeSpans4.complete, cubeModeSpans5.complete⟩⟩⟩, ⟨⟨cubeModeSpans6.complete, ⟨cubeModeSpans7.complete, cubeModeSpans8.complete⟩⟩, ⟨cubeModeSpans9.complete, ⟨cubeModeSpans10.complete, cubeModeSpans11.complete⟩⟩⟩⟩, ⟨⟨⟨cubeModeSpans12.complete, ⟨cubeModeSpans13.complete, cubeModeSpans14.complete⟩⟩, ⟨cubeModeSpans15.complete, ⟨cubeModeSpans16.complete, cubeModeSpans17.complete⟩⟩⟩, ⟨⟨cubeModeSpans18.complete, ⟨cubeModeSpans19.complete, cubeModeSpans20.complete⟩⟩, ⟨cubeModeSpans21.complete, ⟨cubeModeSpans22.complete, cubeModeSpans23.complete⟩⟩⟩⟩⟩

end Seven.GateBits.cubeModeTable
