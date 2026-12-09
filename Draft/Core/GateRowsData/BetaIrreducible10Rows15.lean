module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows15

def input0 : Chunk := ⟨118,
      wordBlock 18 60 0x116b446f21252c495b126a84aca852a21c2d8734a201d88876222588a02228588ac226f18aa662aa18ab262ae18b0762c258b0b64033908d642809122244a891b2a46f292a264ac992bca4cadc42b7111ac446f12a8c4c031318c4d9314a8c5c4b1754c82d722b0c8c032318c8cc32364c9d274133d052f42a8d0cc34689d1c4815ac08e962235 ++
      wordBlock 18 60 0x8434a10ea86b8a1ce290876443591b471b12ca237475105eb019aa076481daa096342b5c0ae904953125ce16d286b4a1ca0892362c8d8b27646f19306e4cd1c44ab12a0c4ca31528c8237248dc9403274cc9d932774ca2774113d1aa746b1d1cab4771d244f491bd2c2813a405570179406348195b066541d940969425ad0a6742b590ad842da5 ++
      wordBlock 18 1 0x1ba2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m2550.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨119,
      wordBlock 18 60 0x1132445ad11b2848ca1256c4992126a84b4b8487a122e848da128084b5a12f685b5a1a1b88876228588bda2a1b8aa222a898aa622aa08ab862af18b0762c258b0b62ca08b296423590ac244a891a2246ca928ce4ac9c4aa31318c4d7316a8c8ad72318c8cc32364c9a232918cad6742a8d0ac3454bd1c2b4710d1cc0454b872a22235c5c434688 ++
      wordBlock 18 48 0xc95d24ad1c9533255ccac034573d2c4c13a2066a8254c0957045731234449738489a12e68585a162e86a821c988aa022ab0910ce4af1c54631728c62a31b10c8dd32500c946326a0d0c4344add140f452bd1ca3491304e5016d60656c1992093c425490956425a5096b42b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m2550.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨120,
      wordBlock 18 60 0xd246c14ee056b416d605e50195b076501dac0956425a5096b42b610b58444c9116b446ca1252c4aca12d2c4daa840ba142e852a216d68686e1a988734a201d880d620f1898d62a1b8aa222a988aa822ac98abc62ca18b2a644889286e4a3392b2710adc52a31712c5d531910c6d73209dc82d7268dc9ac72918d02b744a8d1a2747491152e4a88 ++
      wordBlock 18 60 0x76a8258d0abc42b5c0ae902d64113a444ee1234448f11254c497312bca10d68507a1616858ba16f686a821cea89076248d8aa022ab08b2664036910ce463691bc64af1933471480c54031518c5ab718a8c64031913c6c431b64c8297248dc94632681c9a1726adc9d332774cad9340b5d05c74503d1ab746b1d1ad74702d1cab4771d22a34903 ++
      wordBlock 18 15 0x210260539817aa06e881da212dce1ae28738a46d1c6c0324a5d02774751d2c4c1d5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m2550.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨121,
      wordBlock 18 60 0x848ba123684a0212d6870ae1cad8734a201d880d6223688a0222a088bda26f18aa662aa18b0762c258b2964033908da428090ac2468891b2a4a8992b264af2932a64cad9332b111ac4a031318c5aa31b5cc82b720b5c8a832300c8c632330c9a232689c9ac72730ca4634132d05cf42a8d0ac34330d1aa346b0d1c2b4710d1d2418d692b2b1710 ++
      wordBlock 18 60 0x8738a46d1c5a83288dcad3013a2066a82b5c0ad902ba4125ce122684a821616858da16a885bda1ad2873aa221e88a6226888b27646a891b2646d291bc64af19306e4c8dc44ab112bc5ca318a8c6d93208dc9d332774cad732b64d044f4310d1c0b472ad1dc416d60656c1b5c076501dac0a6742b590ad842da510ea8494b1256c499212b2a121e ++
      wordBlock 18 2 0xad3210ea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m2550.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨122,
      wordBlock 18 60 0x665422f608d9024c9093c4255909584299d0ad642da510bd844c91252c4b4b136aa101e840ba122e848da12d6852a21a9886b5a1c2b8734a201d888ce22f68a87a2a898aa622aa08aa862ae18b0762c2d900ce442b9122244a892b264ace932b710adc446f1364c52a31918c827720adc82d72363c8d932918d02b74133d0dcf44888687a4233 ++
      wordBlock 18 60 0xad321ce29084e4ad1c8533288d04b9812ee06b581ba4076482b5c0ad902ba4115cc48f11254c497312b244ace1352e12168489a1a2686a821cea892222c858b2364af19302e4c139306f131bc54631528c62a31900c6c432174c8dd32488c94032518ca2172900cad934113d0c6f432bd220348a8d240b491304bd8139404e9018d20656c1992 ++
      wordBlock 18 1 0x1da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m2550.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨123,
      wordBlock 18 60 0x11b2846f212b284b4b840ba122e84a0212d6852a21ad68734a221d88896228088bda26f18a86e2a898ab262c1d8b0962c2d8b286402b900ce42809122246ca91bca4a8992bca4c2dc4aa31300c4c6314a8c5c4b211bc85732285c8a8322b0c8c632330c8d93411bd04af4133d056f4173d0aa342b0d0dcf4689d1c4b47498687a1ca8888d64233 ++
      wordBlock 18 58 0x5ba81ba209e90458511b444b9a8738a46d1c5cab475104b9817ac06b58254c096742b490ad702ba412d6e12168489a1a2686bda1c98872822a818b2362c9d91b2646f19334712a0c54a3248dc94032518c9d332764c9dd32b64d044f4313d1aa74702d1cab477104b58155c05e501b5c0765022f60969425ad09bc42b590ad8445ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m2550.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨124,
      wordBlock 18 60 0x76b025490956425610969425ad09bc42da51132444ce116b4494b1256e101e840ba14a885b5a1c2b8734a201d880d620f18887622a0898d62c1d8b0962c2d900ce40f2908d6428090ac244889332b111ac4c031318c4d731364c52a3209dc82d72280c8ac32318c8cc32364c9a3740a9d04cf414bd0a0342a8d0cc34488d1a2415ac08e962235 ++
      wordBlock 18 60 0x539a1ce291b47254cca23747510667419aa076481daa09570258d09e944953125ce10d684a62141e8585a162e87282268d908b6463691b2646f19304e4c1bc44ab12a0c4ca3155cc646b191bc823720a5c8dd32500c94632559c958726a5c9ab74113d0c434480d12374500d1ac74771d240b4913d246c14ee0557016d6063481992066541d94 ++
      wordBlock 18 2 0x8409a10e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m2550.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨125,
      wordBlock 18 60 0x932425590958425a5096b444ce1152445ad123284992126a84b4b840ba121e848ba123684a0212d684bda142e85b5a1ad68807620f188a0226358a87a422b90a02468891bca4a0b928cf111bc4c631918c6d7320adc82d7215cc8a0322a0c8c632330c8d8f2364c9a372749ca463411bd05cf42a8d0ac34373d1aa346b0d1c434730d1d271710 ++
      wordBlock 18 51 0x216a00539a26a591b4716a0ca22013a2066a81ad60963427a50ad702ba48489a12a08507a161685aa21a168689a1ae688a62241d89216248d89a362ae691236463691a3646d291bc71728c62a3208dc8dd32485c923726a5cad934113d0c4f491004d70139404e9014ee05b581b5c08bd82364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m2550.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span2550 : BetaIrreducible10Modes.m2550.Ranked models[3]! BetaPrefixes.p331 46 54 :=
  ((((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible10Rows15
