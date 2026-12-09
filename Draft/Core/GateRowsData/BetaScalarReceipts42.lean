module

public import Draft.Core.GateRowsData.ScalarOrbit3x2566Join
public import Draft.Core.GateRowsData.BetaIrreducible19Book
public import Draft.Core.GateRowsData.BetaIrreducible19Expanded
public import Draft.Core.GateRowsData.BetaIrreducible8Book
public import Draft.Core.GateRowsData.BetaIrreducible8Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts42

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2566 : Scalars.Receipt GateBits.models[3]! 2566 beta1betaModes.m2566.bad :=
  ScalarOrbit3x2566.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible19Book.complete2566

def row2568_addresses : Array Nat := (wordBlock 11 60 0x8810c210410800fc1f03d0780ec1d0390700dc1b0350680cc190310600bc1702d0580ac1502905009c1302504808c1102104007c0f01d03806c0d01903005c0b01502804c090110200280480800e01800800 ++
      wordBlock 11 60 0x29a530a594a292520a394628a5109c93826e4c89893025e4a89492824e498350690d019c330650c818c310610c017c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c23045 ++
      wordBlock 11 60 0x37a6f0dd9ba3726e0db9b636a6d0d99b23626c0d79ae35a6b0bb9762ea5d0b99722e25c0b796e2da5b0b596a2d25a0b39662ca590b19622c2580af95e2ba570ad95a2b2560ab9562aa550a99522a2540a794e ++
      wordBlock 11 60 0x55eab956aac556aa954aa854ea9952aa45467b0f59ea3d27a0f39e63ca790f19e23c2780ef9de3ba770ed9da3b2760eb9d63aa750e99d23a2740e79ce39a730e59ca392720e39c638a710e19c2382700df9be ++
      wordBlock 11 60 0x636c698cb1862ec598ab14626c4988b1061ec3986b0c616c2984b0860ec1982b04606c01732e559eb3966acc596b2964ac858eb1962ac4586b0960ac057eaf95eabc576ae95cab856ead95aab4566ac958ab0 ++
      wordBlock 11 60 0x7e6f65ec3d77acf55ea3d37a4f45e83ca792f21e3bc678af11e1bc2782f01dd3b976edcdb93716e0dbdb736d66ecd99ab34666cc998b3065ecb996b2c656ca994b2864ec9992b24646c8990b2063ec798eb1c ++
      wordBlock 11 60 0x8d51a616c2c8570aa14c2884f09a12c2484708a10c2083f07a0ec1c83706a0cc1882f05a0ac1482704a08c1081f03a06c0c81702a04c0880f01a02c0480700a00c007feff9febfc7f6fe9fcbf87eefd9fabf4 ++
      wordBlock 11 60 0x1a2338668d81ae350698d019e3306580f01c0300580d00a0124a4939252464848f91d2364648b9152264448790d216424839052064047f8fd1f63e47b8f51e63c4778ed1d63a4738e51c63846f8dd1b63646b ++
      wordBlock 11 60 0x1e83cc790fe1fa3e87c8f61ea3c4780ee1de3ac750e71cc388708ed1d83a4740e51c838c700df20a4108191422a44c891112204348610921045c8b10f21c42c8510720c408808db1b83746f0da1b23586a8d2 ++
      wordBlock 11 60 0x32a650c618830e644c818f31c634c598a312618c217b2f4614c0980306608bf97e2fa5f0bc978286508a09362664d49a12e25a498941272404849111f24848c9291e2384748d91a232460800ff1f83ec7c0f7 ++
      wordBlock 11 60 0x520a2d4228950ea21432855069ed3d27c4e69c938a6e4da9b13ba764f29e13aa744e09bd35a6a4cc99d32a644d29a131a62348694cd19b332648c99aa3526acd41a734c688d199e33a684d019f33865ccc196 ++
      wordBlock 11 60 0x5bcb5d6b2d85a2b41692b6568acd5aaaf55aab1572a754caa15d2b856eae558ab0564aa954aab548a8d52aa1540a754fa9e538a514aa96522a4d4927f504a054027e4faa894da9a52ea654c28f51aa394628a ++
      wordBlock 11 60 0x6c4d25a3b45694d21a3344686d31a5b586aed81af35c6c2d7daeb5b6b4d65ab3556a6d45a834e6a8d49a7b4d684d05a033e67aced9cb3f678ce99c3025febf9702df5c2b696cadb5a8b4d6aae35c4b916eadc ++
      wordBlock 11 60 0x87f1021f43c87b0de1b4308730e21dc3a86b0ca1a4338630be173e97d4fc1f93f17defb5f73ec7d6f3de5bcc79cf35e0bc078af11e1bc277eef9dc3b576ced1d9bb2762ec1b5b6a6d2d95b236c6d0d9db3363 ++
      wordBlock 11 60 0xa2343284507a1542683505a0741281501a1d43685d009ff3fa7ecfc8c71722dc588af19a324658c51822fc618bd1762d45989912a24c4b89f1422744d89110a22c438891a233c528a315a2ac548a711e23441 ++
      wordBlock 11 60 0x14e2704d8a614a2684c89812e2084187e0fe204400770ec1f43e0750e81ec3d0730e41e43c0710e01bc3706c0d61b401802a4b49291d22a4d4868dd1aa334528ad13a4f47e8ed1ea414728c516a2f44a87d10 ++
      wordBlock 11 60 0x186308648c8194304600bf18e3185e8be12c2545b0b51782ec5a0b31642e85c8b11602e05b8af15c24c4a08b114248488891102404788710c2384688c10a210568ac156290518a01442844f8aa1522784e8a8 ++
      wordBlock 11 60 0x41e86d0d21943a8710c20d41c82904a0840e82d0621542885d0b2133fc81902a0440680900a003f87ecfe9ff3f07dcfb1fa3e67c8fa9f43e27c0f79f93dc7b4a013e27e4f49d93a2784ac9612724c4a0620c5 ++
      wordBlock 11 60 0x4bc91922a4248291121a5b4808fd1ea3c47c9552c25a4b29512ba5649e93929a524a094526a3a4728ed16a2f45c8e11ba364668c91aa344628c115a2c45089d1322544888d152294448850921144087d0f210 ++
      wordBlock 11 60 0x6fec057eafc5e0bc978af95f6be976aef5dcbd97c2f75d4bb175af35eabd173ae95d0abd562ae55aae95bab9570aa555aaa56cacd5aab454caa153ab0564ac551aa554893125a4949092923a5f4c09852ea5c ++
      wordBlock 11 60 0x776ebdd63ae75aea5d5baa748e8dd13a0742ea1d3ba674ae7dcf39a73ae65ce398736e5dcb395728e31c5b90726e3dc938e722e35c5389710e1dbbb7b6f4dd9bcb756f0dd1bf37d6f8e0dc1386702e15c0384 ++
      wordBlock 11 60 0x99d33e63cb295f2c6584c598d2aa54cae9572b256cc498728e544a794d29252c9993125e5049f9452864e49e93726a4ec9692af95f33e47c6f89f0be07bef9df43dd7bcf71edbda786f09e0bc078af11de3bd ++
      wordBlock 11 60 0x9f33ee7d4ed9d93ba7c4eb9d33aa744e79ef3d67b4e69c939671cd49c53866f4dd9c137e6dcdc9b336a6c4d79a735a6acd29a33425dcc29832ea5ccbf97d30259cb896f2da5acb497b2f266ccb99533264cc8 ++
      wordBlock 11 6 0x279cf29e33c27a4ef).toArray

theorem row2568_length : List.length BetaIrreducible8Expanded.m2568.bad = 1386 := by decide +kernel

theorem row2568_window0 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 0 100 = true := by decide +kernel

theorem row2568_window1 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 100 100 = true := by decide +kernel

theorem row2568_window2 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 200 87 = true := by decide +kernel

theorem row2568_window3 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 287 70 = true := by decide +kernel

theorem row2568_window4 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 357 59 = true := by decide +kernel

theorem row2568_window5 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 416 53 = true := by decide +kernel

theorem row2568_window6 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 469 48 = true := by decide +kernel

theorem row2568_window7 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 517 44 = true := by decide +kernel

theorem row2568_window8 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 561 41 = true := by decide +kernel

theorem row2568_window9 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 602 39 = true := by decide +kernel

theorem row2568_window10 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 641 36 = true := by decide +kernel

theorem row2568_window11 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 677 35 = true := by decide +kernel

theorem row2568_window12 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 712 33 = true := by decide +kernel

theorem row2568_window13 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 745 32 = true := by decide +kernel

theorem row2568_window14 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 777 30 = true := by decide +kernel

theorem row2568_window15 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 807 29 = true := by decide +kernel

theorem row2568_window16 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 836 28 = true := by decide +kernel

theorem row2568_window17 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 864 28 = true := by decide +kernel

theorem row2568_window18 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 892 27 = true := by decide +kernel

theorem row2568_window19 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 919 26 = true := by decide +kernel

theorem row2568_window20 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 945 25 = true := by decide +kernel

theorem row2568_window21 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 970 25 = true := by decide +kernel

theorem row2568_window22 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 995 24 = true := by decide +kernel

theorem row2568_window23 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1019 23 = true := by decide +kernel

theorem row2568_window24 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1042 23 = true := by decide +kernel

theorem row2568_window25 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1065 22 = true := by decide +kernel

theorem row2568_window26 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1087 22 = true := by decide +kernel

theorem row2568_window27 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1109 22 = true := by decide +kernel

theorem row2568_window28 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1131 21 = true := by decide +kernel

theorem row2568_window29 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1152 21 = true := by decide +kernel

theorem row2568_window30 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1173 20 = true := by decide +kernel

theorem row2568_window31 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1193 20 = true := by decide +kernel

theorem row2568_window32 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1213 20 = true := by decide +kernel

theorem row2568_window33 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1233 19 = true := by decide +kernel

theorem row2568_window34 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1252 19 = true := by decide +kernel

theorem row2568_window35 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1271 19 = true := by decide +kernel

theorem row2568_window36 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1290 19 = true := by decide +kernel

theorem row2568_window37 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1309 18 = true := by decide +kernel

theorem row2568_window38 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1327 18 = true := by decide +kernel

theorem row2568_window39 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1345 18 = true := by decide +kernel

theorem row2568_window40 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1363 18 = true := by decide +kernel

theorem row2568_window41 : Scalars.locatedWindow BetaIrreducible8Expanded.m2568.bad beta1betaModes.m2568.bad row2568_addresses 1381 5 = true := by decide +kernel

theorem row2568 : Scalars.Receipt GateBits.models[3]! 2568 beta1betaModes.m2568.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible8Modes.m2568) (expanded := BetaIrreducible8Expanded.m2568.bad)
    (ids := BetaPrefixes.p331) (addresses := row2568_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible8Book.complete2568
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2568_window0 row2568_window1) row2568_window2) row2568_window3) row2568_window4) row2568_window5) row2568_window6) row2568_window7) row2568_window8) row2568_window9) row2568_window10) row2568_window11) row2568_window12) row2568_window13) row2568_window14) row2568_window15) row2568_window16) row2568_window17) row2568_window18) row2568_window19) row2568_window20) row2568_window21) row2568_window22) row2568_window23) row2568_window24) row2568_window25) row2568_window26) row2568_window27) row2568_window28) row2568_window29) row2568_window30) row2568_window31) row2568_window32) row2568_window33) row2568_window34) row2568_window35) row2568_window36) row2568_window37) row2568_window38) row2568_window39) row2568_window40) row2568_window41); rw [row2568_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts42
