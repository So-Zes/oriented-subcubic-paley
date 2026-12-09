module

public import Draft.Core.GateRowsData.BetaIrreducible11Book
public import Draft.Core.GateRowsData.BetaIrreducible11Expanded
public import Draft.Core.GateRowsData.BetaIrreducible12Book
public import Draft.Core.GateRowsData.BetaIrreducible12Expanded
public import Draft.Core.GateRowsData.BetaIrreducible14Book
public import Draft.Core.GateRowsData.BetaIrreducible14Expanded
public import Draft.Core.GateRowsData.BetaIrreducible22Book
public import Draft.Core.GateRowsData.BetaIrreducible22Expanded
public import Draft.Core.GateRowsData.BetaIrreducible23Book
public import Draft.Core.GateRowsData.BetaIrreducible23Expanded
public import Draft.Core.GateRowsData.BetaIrreducible26Book
public import Draft.Core.GateRowsData.BetaIrreducible26Expanded
public import Draft.Core.GateRowsData.BetaIrreducible27Book
public import Draft.Core.GateRowsData.BetaIrreducible27Expanded
public import Draft.Core.GateRowsData.BetaIrreducible33Book
public import Draft.Core.GateRowsData.BetaIrreducible33Expanded
public import Draft.Core.GateRowsData.BetaIrreducible36Book
public import Draft.Core.GateRowsData.BetaIrreducible36Expanded
public import Draft.Core.GateRowsData.BetaIrreducible6Book
public import Draft.Core.GateRowsData.BetaIrreducible6Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts1

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row850_addresses : Array Nat := (wordBlock 9 60 0x31988c2602f978ba5c2d968b2582b95872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098480c050200c0400 ++
      wordBlock 9 60 0xa6cf2773a9cce26f3699cca5f0f87436190b8542611077cbe1eef67abd1e6f278bc1deee76b9dcce43d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca64 ++
      wordBlock 9 60 0x65b258ec5653218cc4602fd7c512a950a6522813c9c4d26118884321104803e1e0f496492511c90451f8e876190c05c2c150a04c241d0e06c34110803c1c0d00d46a14f ++
      wordBlock 9 60 0xa4d329147a34d6693196cae552993ca24d2e9641a0b01813f9fafa8240e00ff7e3edd6ec72b81c6e270b7db8db6bb59aad46d365b0c161b09bcdd69b49a0ce663459ecd ++
      wordBlock 9 60 0x50a9140a34fa65309a4b25528934ba45249047a39048d4622d148940a00fe8843a1908853f20cf87d0a85026120e870361a0c8602e160602c14090401eb157ab53a974a ++
      wordBlock 9 60 0xa04fe7d3d9847e4b239248a431e90476371c8a44e3519894622f118845a2ae9753a176bd5d2f1729e5c2d96ab459add64b14ea7136b057ab95aa9562a156a75529944a5 ++
      wordBlock 9 9 0x155aa54ea542a2d128741).toArray

theorem row850_length : List.length BetaIrreducible27Expanded.m850.bad = 369 := by decide +kernel

theorem row850_window0 : Scalars.locatedWindow BetaIrreducible27Expanded.m850.bad beta1betaModes.m850.bad row850_addresses 0 100 = true := by decide +kernel

theorem row850_window1 : Scalars.locatedWindow BetaIrreducible27Expanded.m850.bad beta1betaModes.m850.bad row850_addresses 100 100 = true := by decide +kernel

theorem row850_window2 : Scalars.locatedWindow BetaIrreducible27Expanded.m850.bad beta1betaModes.m850.bad row850_addresses 200 87 = true := by decide +kernel

theorem row850_window3 : Scalars.locatedWindow BetaIrreducible27Expanded.m850.bad beta1betaModes.m850.bad row850_addresses 287 70 = true := by decide +kernel

theorem row850_window4 : Scalars.locatedWindow BetaIrreducible27Expanded.m850.bad beta1betaModes.m850.bad row850_addresses 357 12 = true := by decide +kernel

theorem row850 : Scalars.Receipt GateBits.models[3]! 850 beta1betaModes.m850.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible27Modes.m850) (expanded := BetaIrreducible27Expanded.m850.bad)
    (ids := BetaPrefixes.p331) (addresses := row850_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible27Book.complete850
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row850_window0 row850_window1) row850_window2) row850_window3) row850_window4); rw [row850_length]; exact h))

def row856_addresses : Array Nat := (wordBlock 7 60 0x74d9bbe76e1cb46acc793244088e1a140dcb76acd8af5aad4a74a8ca93223c68b05f9f3c74e1b3464c172c54a0c16284880e18100 ++
      wordBlock 7 60 0xcda7467cbb36e3c9830e2bf76f4384b96b258ad8aa5ec14294e912a6448d021080fcfaefcb8f4e7e3af6dfc26d09f3a64b8901e3d ++
      wordBlock 7 3 0x1af56e).toArray

theorem row856_length : List.length BetaIrreducible23Expanded.m856.bad = 123 := by decide +kernel

theorem row856_window0 : Scalars.locatedWindow BetaIrreducible23Expanded.m856.bad beta1betaModes.m856.bad row856_addresses 0 100 = true := by decide +kernel

theorem row856_window1 : Scalars.locatedWindow BetaIrreducible23Expanded.m856.bad beta1betaModes.m856.bad row856_addresses 100 23 = true := by decide +kernel

theorem row856 : Scalars.Receipt GateBits.models[3]! 856 beta1betaModes.m856.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible23Modes.m856) (expanded := BetaIrreducible23Expanded.m856.bad)
    (ids := BetaPrefixes.p331) (addresses := row856_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible23Book.complete856
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row856_window0 row856_window1); rw [row856_length]; exact h))

def row858_addresses : Array Nat := (wordBlock 8 60 0x979695949392918e8d8887844847464544434241403f3e3d3c3b3a3938373635343332312524232221201f1e1d1c1b15141211100f09050403020100 ++
      wordBlock 8 60 0x8b868283767f7e7d7b7a81807c7877796f6e7074737175726d6c302d2c2e2b2f2a28262927191a130f11100e080607010002c1bebd9e9d9c9b9a9998 ++
      wordBlock 8 60 0x625e61696b6a5b5d5c58575a59565554535251504f4e4d4a494c4b181716100f110d0c0a0b000201c5c0bfbcbbbab6b8b7b9b3b5b4b2b1b0af908f8c ++
      wordBlock 8 30 0xc4c3c2a9a8a7aea4a6a5adabacaaa3a2a1a09f898a85676866656463605f).toArray

theorem row858_length : List.length BetaIrreducible12Expanded.m858.bad = 210 := by decide +kernel

theorem row858_window0 : Scalars.locatedWindow BetaIrreducible12Expanded.m858.bad beta1betaModes.m858.bad row858_addresses 0 100 = true := by decide +kernel

theorem row858_window1 : Scalars.locatedWindow BetaIrreducible12Expanded.m858.bad beta1betaModes.m858.bad row858_addresses 100 100 = true := by decide +kernel

theorem row858_window2 : Scalars.locatedWindow BetaIrreducible12Expanded.m858.bad beta1betaModes.m858.bad row858_addresses 200 10 = true := by decide +kernel

theorem row858 : Scalars.Receipt GateBits.models[3]! 858 beta1betaModes.m858.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible12Modes.m858) (expanded := BetaIrreducible12Expanded.m858.bad)
    (ids := BetaPrefixes.p331) (addresses := row858_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible12Book.complete858
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row858_window0 row858_window1) row858_window2); rw [row858_length]; exact h))

theorem row866 : Scalars.Receipt GateBits.models[3]! 866 beta1betaModes.m866.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible33Modes.m866) (expanded := BetaIrreducible33Expanded.m866.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 4 21 0xd987021eba4102c653210).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible33Book.complete866
    (by decide +kernel) (by decide +kernel)

theorem row868 : Scalars.Receipt GateBits.models[3]! 868 beta1betaModes.m868.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible26Modes.m868) (expanded := BetaIrreducible26Expanded.m868.bad)
    (ids := BetaPrefixes.p331) (addresses := (wordBlock 6 54 0xcf0b6ca298df59551349140f34ecb0bee9e68a071b75a657605103c70aea96485e30b289207182040).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible26Book.complete868
    (by decide +kernel) (by decide +kernel)

theorem row870 : Scalars.Receipt GateBits.models[3]! 870 beta1betaModes.m870.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible14Modes.m870) (expanded := BetaIrreducible14Expanded.m870.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 2 3 0x24).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible14Book.complete870
    (by decide +kernel) (by decide +kernel)

theorem row874 : Scalars.Receipt GateBits.models[3]! 874 beta1betaModes.m874.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible22Modes.m874) (expanded := BetaIrreducible22Expanded.m874.bad)
    (ids := BetaPrefixes.p331) (addresses := (wordBlock 7 60 0xad4e7cd8d162437af9e3b46752a4448501f3c68c9c362c509116aad4a13a3c28301fa9509d3182e58a9426488901e3868c0608080 ++
      wordBlock 7 33 0x5cb362951992e54990e9cb86ec58366abd73464cd62d56a83860a12dd7).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible22Book.complete874
    (by decide +kernel) (by decide +kernel)

def row876_addresses : Array Nat := (wordBlock 8 60 0xa8a7a6a5a1a09f9c8d8c8b8a838281807f7e79786a696867666261605d302f2e2d2c2b2a2928272625242322131211100f0e0d0c0b0a090807060100 ++
      wordBlock 8 60 0xb4b2b3a2a4a39d9b9a99988988878684857d7c76777574736364655e5c58575a5956555b54525351504f4e21201d1c1e1b191f1a18171516140405a9 ++
      wordBlock 8 60 0xaeadacaaab9e94959796939291908e8f7a7b7271706e6f6d6b6c5f4c48474649454b4a4442434d41403f3e3d3c3a3b3937363835343332310203b5b6 ++
      wordBlock 8 3 0xb0b1af).toArray

theorem row876_length : List.length BetaIrreducible11Expanded.m876.bad = 183 := by decide +kernel

theorem row876_window0 : Scalars.locatedWindow BetaIrreducible11Expanded.m876.bad beta1betaModes.m876.bad row876_addresses 0 100 = true := by decide +kernel

theorem row876_window1 : Scalars.locatedWindow BetaIrreducible11Expanded.m876.bad beta1betaModes.m876.bad row876_addresses 100 83 = true := by decide +kernel

theorem row876 : Scalars.Receipt GateBits.models[3]! 876 beta1betaModes.m876.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible11Modes.m876) (expanded := BetaIrreducible11Expanded.m876.bad)
    (ids := BetaPrefixes.p331) (addresses := row876_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible11Book.complete876
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row876_window0 row876_window1); rw [row876_length]; exact h))

theorem row882 : Scalars.Receipt GateBits.models[3]! 882 beta1betaModes.m882.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible6Modes.m882) (expanded := BetaIrreducible6Expanded.m882.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0x72e17ae5ab1a3262d59b024449901220284000458a0c1c1828505fba6ed8e9c3668c982e58a941e3868c16284880e182840608080 ++
      wordBlock 7 36 0x8b121bd78ed52b46894264a913a93c8501f0a1058a040c48802003078f1a03e).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible6Book.complete882
    (by decide +kernel) (by decide +kernel)

theorem row896 : Scalars.Receipt GateBits.models[3]! 896 beta1betaModes.m896.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible36Modes.m896) (expanded := BetaIrreducible36Expanded.m896.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0x56a15292c54a132048886101c20200141818d162438505cb86ed9ab466c98b05eb969b3464c171e3868c16284880e182840608080 ++
      wordBlock 7 60 0xa73a8d29f425ca9b324c790bd92e62b58264e952234288fa03878e870c201050210003b362bd6a95603f7cf5e3b74c57ad64c172c).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible36Book.complete896
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.BetaScalarReceipts1
