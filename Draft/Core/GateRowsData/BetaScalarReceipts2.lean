module

public import Draft.Core.GateRowsData.BetaIrreducible12Book
public import Draft.Core.GateRowsData.BetaIrreducible12Expanded
public import Draft.Core.GateRowsData.BetaIrreducible14Book
public import Draft.Core.GateRowsData.BetaIrreducible14Expanded
public import Draft.Core.GateRowsData.BetaIrreducible15Book
public import Draft.Core.GateRowsData.BetaIrreducible15Expanded
public import Draft.Core.GateRowsData.BetaIrreducible22Book
public import Draft.Core.GateRowsData.BetaIrreducible22Expanded
public import Draft.Core.GateRowsData.BetaIrreducible23Book
public import Draft.Core.GateRowsData.BetaIrreducible23Expanded
public import Draft.Core.GateRowsData.BetaIrreducible25Book
public import Draft.Core.GateRowsData.BetaIrreducible25Expanded
public import Draft.Core.GateRowsData.BetaIrreducible27Book
public import Draft.Core.GateRowsData.BetaIrreducible27Expanded
public import Draft.Core.GateRowsData.BetaIrreducible29Book
public import Draft.Core.GateRowsData.BetaIrreducible29Expanded
public import Draft.Core.GateRowsData.BetaIrreducible33Book
public import Draft.Core.GateRowsData.BetaIrreducible33Expanded
public import Draft.Core.GateRowsData.BetaIrreducible34Book
public import Draft.Core.GateRowsData.BetaIrreducible34Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts2

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row898 : Scalars.Receipt GateBits.models[3]! 898 beta1betaModes.m898.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible29Modes.m898) (expanded := BetaIrreducible29Expanded.m898.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0x7ed9ab160c96ab54bd72c52a138b1e3868c0200284060a3c68b121c272e1bb466c98b0305cb15284c91120284880e182840608080 ++
      wordBlock 7 42 0x22c4870a3c67cf5e3b74c193146991244a8501f3c74e1b34641820200284870a3c68b120c0).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible29Book.complete898
    (by decide +kernel) (by decide +kernel)

theorem row902 : Scalars.Receipt GateBits.models[3]! 902 beta1betaModes.m902.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible34Modes.m902) (expanded := BetaIrreducible34Expanded.m902.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 4 12 0xa872b6519430).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible34Book.complete902
    (by decide +kernel) (by decide +kernel)

def row904_addresses : Array Nat := (wordBlock 8 60 0x696867666564636261605f5e5d5c5b5a5958575655545352513837363534333231302f2e2d2c2b2a2928272625242322211409080706050403020100 ++
      wordBlock 8 60 0xa3504f4d4c4e4b4a3e3d3a3949484746454241403f44433b3c20121311100f0d0c0b0e0af5f4f3dad9d8d7d6d5d4c9c8c7c6c5c4c3c2c1c06d6c6b6a ++
      wordBlock 8 60 0x6e1f1a1d191c1b181715161ef8f7f6f2f1f0efeeedecd1cfcecdcccbd3d2d0cabbbab9b6b5b4b3bfbdbebcb8b7adacaba8a7a6a5b2b1b0afaea9aaa4 ++
      wordBlock 8 60 0xe3e2e1e0dedfdbdd9b9a9ca2a199989f9ea09d97968a89889592949391908f8e8d87868c8b818085847f838270717d7e7b7c7a78797776757473726f ++
      wordBlock 8 12 0xfbfaf9e5eae9e8e7ebe6dce4).toArray

theorem row904_length : List.length BetaIrreducible27Expanded.m904.bad = 252 := by decide +kernel

theorem row904_window0 : Scalars.locatedWindow BetaIrreducible27Expanded.m904.bad beta1betaModes.m904.bad row904_addresses 0 100 = true := by decide +kernel

theorem row904_window1 : Scalars.locatedWindow BetaIrreducible27Expanded.m904.bad beta1betaModes.m904.bad row904_addresses 100 100 = true := by decide +kernel

theorem row904_window2 : Scalars.locatedWindow BetaIrreducible27Expanded.m904.bad beta1betaModes.m904.bad row904_addresses 200 52 = true := by decide +kernel

theorem row904 : Scalars.Receipt GateBits.models[3]! 904 beta1betaModes.m904.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible27Modes.m904) (expanded := BetaIrreducible27Expanded.m904.bad)
    (ids := BetaPrefixes.p331) (addresses := row904_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible27Book.complete904
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row904_window0 row904_window1) row904_window2); rw [row904_length]; exact h))

theorem row906 : Scalars.Receipt GateBits.models[3]! 906 beta1betaModes.m906.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible15Modes.m906) (expanded := BetaIrreducible15Expanded.m906.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 4 15 0xea978db435c6210).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible15Book.complete906
    (by decide +kernel) (by decide +kernel)

theorem row910 : Scalars.Receipt GateBits.models[3]! 910 beta1betaModes.m910.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible23Modes.m910) (expanded := BetaIrreducible23Expanded.m910.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 27 0x66f862d4941f54ac5f0734369c8c520c40).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible23Book.complete910
    (by decide +kernel) (by decide +kernel)

theorem row912 : Scalars.Receipt GateBits.models[3]! 912 beta1betaModes.m912.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible12Modes.m912) (expanded := BetaIrreducible12Expanded.m912.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0x7cf5db560bd52c56a53a84c952121e4480e0c14203101c08004e9cb86ed98ae5ab15aa305cb15284c68c16284880e182840608080 ++
      wordBlock 7 33 0x40890e0c268cd92b54b10a34480f9e3a70d9934101880e182800405fbc).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible12Book.complete912
    (by decide +kernel) (by decide +kernel)

def row920_addresses : Array Nat := (wordBlock 7 60 0x8080050606ddaa74a7ce9b325ca93223c68b121c28301fb86ed19b262c17ae5ab15aa52a1392224078e1a3058a0e182840608080 ++
      wordBlock 7 60 0x3654b96284c1050210003bf7ac59a3421c18109fcd95325c9911e34588f5f366ac17ac56a13b262b572954951214c9119e407c488 ++
      wordBlock 7 42 0x2edcaf5aad4911a2c7890e14180fe6ca992e4bb78e9cac56c98a954c17a750b969d3260e1a).toArray

theorem row920_length : List.length BetaIrreducible33Expanded.m920.bad = 162 := by decide +kernel

theorem row920_window0 : Scalars.locatedWindow BetaIrreducible33Expanded.m920.bad beta1betaModes.m920.bad row920_addresses 0 100 = true := by decide +kernel

theorem row920_window1 : Scalars.locatedWindow BetaIrreducible33Expanded.m920.bad beta1betaModes.m920.bad row920_addresses 100 62 = true := by decide +kernel

theorem row920 : Scalars.Receipt GateBits.models[3]! 920 beta1betaModes.m920.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible33Modes.m920) (expanded := BetaIrreducible33Expanded.m920.bad)
    (ids := BetaPrefixes.p33) (addresses := row920_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible33Book.complete920
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row920_window0 row920_window1); rw [row920_length]; exact h))

def row922_addresses : Array Nat := (wordBlock 9 60 0x3c9e0ee763a9d0e67226930964a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d06632188c05e2e168b0562a148a04e170b0281208038180a04018080200 ++
      wordBlock 9 60 0xa1506813f9f4f6532893c9a4b2491c8a43208fc7a3b1c8dc6a33188bc421f0e4ca612e964aa51269248a411e8e46a31168a44a210e8642a11068240a00fe7e3e9f0f67a ++
      wordBlock 9 60 0x37164b0572b148a24f271b4d86a349acd06731998ca643117cbc5d2e180b65a30954a853280a04e29130942a140904c221007034180f05e02fb4ba55269147a35168943 ++
      wordBlock 9 60 0x9acd2673298cc25f2e95caa7937964b62d158a4220f0682c0e0501803fdfd0d8642a130b823e1e6f77b3d5e8ee77bb5d8eb753a5d0e77ebf1f6fa7cbc5e0f2731c4e06f ++
      wordBlock 9 60 0x59ad568b258ab95ab057ab154a95429d56a553291389b4d28c4e291408c4822108743e1c0f06c34180c883037ebcddeed6fb75f2f77abc5d6e973b95c6e13b9c4e67536 ++
      wordBlock 9 60 0xa654ea91289c45bcdd6e36dcae46d365b0d771b89c0df70b598cc162b1186c26ab519ece66b4da4d16833196ca64b2180bf5f31d76bd5e2e944a15027d72b84f2756eb6 ++
      wordBlock 9 33 0x182bfd8adb6cb0d82d76ab4d7ecf66b2d92c768a953ea151af576b95bacd6ab157ab53a9b55).toArray

theorem row922_length : List.length BetaIrreducible25Expanded.m922.bad = 393 := by decide +kernel

theorem row922_window0 : Scalars.locatedWindow BetaIrreducible25Expanded.m922.bad beta1betaModes.m922.bad row922_addresses 0 100 = true := by decide +kernel

theorem row922_window1 : Scalars.locatedWindow BetaIrreducible25Expanded.m922.bad beta1betaModes.m922.bad row922_addresses 100 100 = true := by decide +kernel

theorem row922_window2 : Scalars.locatedWindow BetaIrreducible25Expanded.m922.bad beta1betaModes.m922.bad row922_addresses 200 87 = true := by decide +kernel

theorem row922_window3 : Scalars.locatedWindow BetaIrreducible25Expanded.m922.bad beta1betaModes.m922.bad row922_addresses 287 70 = true := by decide +kernel

theorem row922_window4 : Scalars.locatedWindow BetaIrreducible25Expanded.m922.bad beta1betaModes.m922.bad row922_addresses 357 36 = true := by decide +kernel

theorem row922 : Scalars.Receipt GateBits.models[3]! 922 beta1betaModes.m922.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible25Modes.m922) (expanded := BetaIrreducible25Expanded.m922.bad)
    (ids := BetaPrefixes.p331) (addresses := row922_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible25Book.complete922
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row922_window0 row922_window1) row922_window2) row922_window3) row922_window4); rw [row922_length]; exact h))

theorem row924 : Scalars.Receipt GateBits.models[3]! 924 beta1betaModes.m924.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible14Modes.m924) (expanded := BetaIrreducible14Expanded.m924.bad)
    (ids := BetaPrefixes.p33) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible14Book.complete924
    (by decide +kernel) (by decide +kernel)

theorem row928 : Scalars.Receipt GateBits.models[3]! 928 beta1betaModes.m928.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible22Modes.m928) (expanded := BetaIrreducible22Expanded.m928.bad)
    (ids := BetaPrefixes.p331) (addresses := (wordBlock 7 60 0x8d121c2810562b54a54274c952111e4070a1a30589c77addaa73a6cc97223c68ac582f5cb51a24280f9e3a70d880e182840608080 ++
      wordBlock 7 48 0xc98705fb15eb54ab2a3458ef5fbe78edd3970ddb3566d19193068b962a4c914cb8aedcb34a8d09f262c7).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible22Book.complete928
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.BetaScalarReceipts2
