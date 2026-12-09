module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible7Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible7Rows2

def input0 : Chunk := ⟨8,
      wordBlock 18 60 0x6358191006460195b0898022f608e9023a50932425490958425ad0a460295b109c042f6113244549116b448ca123c8494b1256c49928487a122e848da12a884b5a1a1b8734a1d94876b22235889822a1b8b0762da5908da427090aa24a3392a224ac992b2b101ec40bb10adc4c4316d6c5c4b201dc80d7211bc9a27402bd00cf40add1a234749 ++
      wordBlock 18 39 0x1460c599b2764049801266094604470124404913849821d928a9822a648aa222b5c8ae922c648b5924c88932364d92c49831266c8237215cc89d32676c9a072688d044f4233d0c0f4636d1a3746f1d1c4012d6052a015ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible7Modes.m1083.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 18 60 0x2546095ad258b896d625e509b1b26e90a41d29400a5a5296b4a635298d8ab182ad84aba4310acc488316b4c63631e48ca3332d2d162e45b59184046441195b470b51c644757126f14a07528404a565295b4b0752d644b695467051bc9482b520cd4840521c1494bc40bb111bc4aa31310c4c6316d6c80772035c82b72260c9a274270d1a234689 ++
      wordBlock 18 47 0x97aa29220c4c931bc4ca8932b24cb1332c6918d6466491cd2474491d92476a926604b5712dad524414d4b5364b1076c435b1260c499b12d6c4bdb16a8c81db208dc85732264c899b22f6c8d8f2688c9a37408dd03cb40f6d044f4276d0bcb4303d1a3746f1d1c4094a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible7Modes.m1083.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 18 60 0x368ccdb1336e50dba439234e500396b4e6ca3ac68eb1b3ad30eba44dd2537614e10138464e4093c2d4f1913d644f6a9567655b4557495606d58335640d595b5765166ca59d25681b5a10169025b0b56c445b5316d5c8c8ba32468cbda3a818ea263cad8f34a3da294912528094bda5a1b96b265af19734a5d9498912628098a166a1b9b0766cca ++
      wordBlock 18 60 0x390ad581e598b632359706cb5612d694b6f136d70e68d39ea8eb033ad2536f1559195d125744d5d5c5a32969185a52d6da25b6aa32648cb5a3a668ebc63b648f2163d618f696527094b5a539494e925b5c96d925d92989926b4b9ad666d5c9b6a8b4812d2a4b5002d6b4b62e2d8d8b7922dea8bb612ee88bba435204d500358d8d6d135bc4d792 ++
      wordBlock 18 4 0x350793835988acba36⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible7Modes.m1083.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 18 60 0x55b4557495606d5833561015903571115d645765166ca59d25681b5a10169025b0756c445b5316d5c6c0b9b0766c6a9b8466e201b8816e649ba646e999ba81741d1d88076205d91376649da4476a25db9476e91e01d782b5e8857a469ea89ac0bab066ac3dab4a9ad402bc64af40ad11bb5102d4c9b7346dd13b7652e11ab9216e48db9326ecca ++
      wordBlock 18 60 0x4e3c6e42b56079682b74079e02b7852eb1a5af216e02b4dbc538d255b5967025a40d6daa6c695b8856e919d19476119da1b76c4ddb4b76d6ddb6378655e1a57ad25eb4b7ad65eba2ad216b5adaf182bda5b406ed446b51d2d489b86b6e41db90b6e489b940ee5adbb2b6eda5bb6a9362e4d8d936664d9d937614e1193c2d4f5853da24f6a95636 ++
      wordBlock 18 1 0x13835⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible7Modes.m1083.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 18 60 0x1656c59921891063a419214648d1952465ad1a408695b1a64a32368c99a3a818ed863ca98f2b63cd2948ce5244949d252809686e5a3396a065a8996b265af197652624498a026a1b9ab2a6b4c9ad726c2d9b2366cad9b34ab02eac19ab076ad102b446ad206b4c9af192bd12af68ad076b446ed444b5206dc44b7192dd13b846ee48db9326ec64 ++
      wordBlock 18 60 0x8c8d6b035b80ac33a50d3c435a50e118524616358654b1a21469031a52e32858f20652d696d325b5b96d725b6496e525d64989026b4b9b68a6daa9b6b2b0cead216b4f1af696d01bb4346d0d6b511ae0adb832ae42db940ee518bb236edaabb6b032460c99832f60ce8833a40d52435ad0e34839020e6a85244149d05394153c455491640c5913 ++
      wordBlock 18 2 0xb90ac38f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible7Modes.m1083.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 18 60 0x6e991ba666ed85bba2740cdd07676101d8817644dd99276911da7476a25db9478235e1ad7a101e8807a215eb4c7ae92b02eac19ab0f6ad102b446ad326bc64af68ad033b446ed444b5326d500b540edd12b744edd94b846ee444b9236ec64bb32b30a9cc2b73266cca033302ccd933712cdd875113d446f5681d8a176302d8d936689d9a3766ca ++
      wordBlock 18 56 0x7607ae42bcc8d5e14bac696e02bcc0d7501ed435b602b6e215ba4676119d95b7686ddb5c76d8deb4baf696d446b740ee41db940ee518b96b6ec1dbb0b6ed95bb68aeda5bb6ab322ecca1732f6cd8bb3636cdb4736d6cdbc736f6d491b52f6d4c43535cd58db56d6d5bdb6303d8c6b6685d9b49b02e6c199b8466e205b992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible7Modes.m1083.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 18 60 0xd20435490d6b439020e64852441532455491634459031644c595b1891063a41921464c91953065ad1a408691a1a64a32368cbda3ca98f34a3da28f6aa5244949d252809686e5a33973465cd29765262449a86e6a899ab2a6c1d9b0b66c8d9b32b302ecc91b3266ccd933681cda273749cdd875033d444f5244d5c4b60add8c0b668dd9c4b674c ++
      wordBlock 18 45 0x38f18c8d6521ed407b5646d80ac33a50d11834f10e11852461540c58d61952c69038c98232858ebc63da594b5a5a4496d726ba49b6ab3036cc1db3161cd8db3666cdb5b36f1cdbdb5076d43db5246d58db5674d5b5b5710d80b7614bd85336303d8c603266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible7Modes.m1083.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 18 60 0x2d8d8b7922de88b7aa2ed84bba22ee90d48135400d63635b44d7943686cda3336c6cdb9439214e48d39400e7023a86ceb1b3ad30eba44d8d936464d99938404e1193d614f68956d15606d58335610159035656d5c445765169025b0756c2d5b53330a9cc2b73246cc99b3302ccd933761d444f511bd49135274d4a03608dd82b76244d8c0b66ca ++
      wordBlock 18 52 0x2d0d4baf1390ad58d65a0af50d62d694ba8136d70eb034dbc53da55591958465652d5cd2575715d925a329694b5b3296d925b6896daa5b6b16dadcc1db30f6cc5873236cc9933285ccbdb36d6d41db5159d458f5246d4bdb5363d5b5b56f2d80b7614cd89936303d8c6b66882d204b4a92d400b62e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible7Modes.m1083.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span1083 : BetaIrreducible7Modes.m1083.Ranked models[3]! BetaPrefixes.p33 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible7Rows2
