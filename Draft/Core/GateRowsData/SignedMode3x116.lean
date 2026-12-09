module

public import Draft.Core.GatePackedExceptions
public import Draft.Core.GateRowsData.beta1betaModesPart4

@[expose] public section

/-! # The original signed boundary words at their published positions -/

namespace Seven.GateSheet.SignedMode3x116

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def values : ExceptionBlocks := ⟨23,#[0x6d0cb8d3ac7d9cd17ae51c257da30a97cfd234e5a30b5a458e2a8701fd091d39fb3473f66827c906cf56529da6093a70d074b3b0e96749d2bb93a5540744f4ce71541cbd24368c6e5a3d44a7ec792f057241266438c88849040fdc861fb9063e9ec87911b8f1b531e33963c671878cc80ef7571dabce3a2878730a38c9ecf18375a306ea0601f88b150c141ce0241f64467b488272f10265a2043ec4081b8810311002701f78143bdd78730a7],12,0xbc7cbb5ba0e27fd37cfe4ff9f9fab2105460c69541321c824ec8e903fdd1dd1b9eb69⟩

theorem physical : values.words = beta1betaModes.m116.bad := rfl

end Seven.GateSheet.SignedMode3x116
