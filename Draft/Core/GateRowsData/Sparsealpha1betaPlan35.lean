module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan35

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1577 : Array Nat := (wordBlock 8 60 0xe100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100 ++
      wordBlock 8 4 0xe100e100).toArray
def d1577 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 1 60 0xaaaaaaaaaaaaaaa ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b1577_0 : List Nat := wordBlock 24 60 0x85bf258562e58549d9853c738518d38503918501d88501a78500e38500b284f62b84f37d8438de840b818389ec8387a7837359835d558356a38355ad835331830e7782da6a822d5f821f07821d1d81fedf81d2a77d0f327ca4837c946f7c8a5e7c89cb7c89387c88a57c809b7c78917c70877bfc897bcdd57bc36a7b989f7b35d97b2b867b277e7b25c57b1e517aa89a7a85f57956c57933ef752cd374f6a974d1b774cbc673ea1b73e92673c74573c343735a8f ++
      wordBlock 24 40 0xa3eaa2a3e298a39cafa35e19a35aa7a35a45a359b2a358bda350b3a3434da2e211a28757a27807a2737da236c1a22587a220eda21ed2a21bf59ffe479f73e59ef6b49eb8519e87819e865b9e6cb59a5277977c459508b495078e94fde794fcf294ef7e93cd358fa3138fa0358f7d8f8ebc3d8dfd998ddd71
theorem h1577_0 : d1577.checked b1577_0=true := by decide +kernel

def b1577_1 : List Nat := wordBlock 24 26 0xc84e23c45c32c459e6c45929c4573fc43c57c2ffe9c1bdf9babe67bab8abb96331b80179b01d66b01b7cb01754b0162eb00613ae8118ac61dfac5945aa099fa98d97a8eeb9a8d3eda6e279a63b5d
theorem h1577_1 : d1577.checked b1577_1=true := by decide +kernel

def bad1577 : List Nat := (b1577_0 ++ b1577_1)
theorem ok1577 : d1577.checked bad1577=true :=
  (PointBits.Chart.checked_append _ h1577_0 h1577_1)

def codes1579 : Array Nat := (wordBlock 8 60 0xe100e100e1000000e10000ed000000000000e100e100e1ede100e100e1000000e100e100e1000000e100e1000000000000000000e100e1ed0000 ++
      wordBlock 8 60 0xe100e1000000e10000ed000000000000e100e100e1ede100e100e1000000e100e100e1000000e100e1000000000000000000e100e1ed0000e100e100 ++
      wordBlock 8 8 0xe100e1000000e100).toArray
def d1579 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 6) (.low 6), .directed .zero (.low 6)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x88808100088988808880880000890 ++
      wordBlock 2 60 0x880810008898880888088000089088 ++
      wordBlock 2 8 0x8808).toArray.map (fun i => commands[i]!)⟩

def b1579_0 : List Nat := wordBlock 25 60 0xdfae40ee9995b73d92fb85670da1b526cd51975a5e71ace556d5b933eab7533555fdda9fd8bd4d7266a34bcf519075a8c5bdd36fb069ae9bf4cad07a62c6ad29425e92ea6f496a85a4b358d2329ee8fd6a346d12ba2a5bdd15186e8a830741102da08814d043786821bbb410665a08331d040a4682051f41014fa080a4d03f2de81f9633d1b359e8bb0cf3ec3671e3ab38ecdb9c6b84cc307ae617aa730b1d7445a41a22c8dc1ce34a0e707ee824d07411edb65591db260fed8e519 ++
      wordBlock 25 40 0xfeaeb8ff5743ffab70bfd55c9feaa9b7f536fffa9a59fd3601fe883eff3abe7f9cb3ffcdd95fe6d72fe3e3bbea4c8bf525b2fa1004fa35bd7d1acc5e866cbf32bbb77ad4d3bd4f9dde9a6bef452bf79d153bcd20dde2ad1ea9a81f51d72ba64a3bd24311e782a8f0dcdff80434bc006d9dfd5dfefe6eaf7f1541bf85a8
theorem h1579_0 : d1579.checked b1579_0=true := by decide +kernel

def b1579_1 : List Nat := wordBlock 26 60 0x8eb726e3ac8518eae0f63aa2cd8e9f5263a7a9c8e9b4da3a627d8e3f6163581c28d444163510d48d44042350fdf8d282aa2ff0298a306d628c0c088a68362299188877aaa1dc18c8724a321c8526871197a1c43e286f512e1bcc4186ed2da1311f58494c8a0ad25d82309de0755778097336017595805d40a01087c803ec5a0049d77fe390dff69527fda175ff67ca7fd9da1fed2ad7fab4a5fe87a57f98885fe3c9d7f85c65fdf1957f73045fdbdb67f69a35fd8bc17f60425fd73a37f57811fd5da2 ++
      wordBlock 26 40 0x94c433e5308c594538ee50a10293f94f64fe4aa93f905e4fe38493ca76a49bd02926ef7246a9f58fdebaa3f79c48fa6a5a3db9818f517963d44f08f20a9a3c72928f193f63c3f798f067d63bf4718ef3bb63ba9698ee0f963b5e618ecf8e63b38dd8ecd7fe3b350a8ecc0423b2fdf8ecbc6e3b2eea8eca2663b27a48ec4d663aedd5
theorem h1579_1 : d1579.checked b1579_1=true := by decide +kernel

def b1579_2 : List Nat := wordBlock 26 60 0xb23a3b2c80b16b118baeb84669ae11952b845d6ae11706b043f9ab57b72abbfb2aaef722ab88f4aab7816a9790eaa4effea933f5a9de5aea55942a4ab75a91fa1da42e91e90a5cca42619a8eaa61a33e8ba8b3c04a2cec3e8a8a95a2258fa5b2e2596c22865ae31d96af6665a9815969ca465a4d0d9689e265a1c0a9686b925a19be96863ea5a18989685f525a0bf69682b425a0205967953e59dc81966dbf659942796645e6596bf596544a6594671964eeda592ba2964992654b2d594ffc6a53fdf4 ++
      wordBlock 26 40 0xc515a2314565ec51558b145538c1cb42706726ac19c75f059216c163e67010935bfd9cbeff5f25bfbabb6fdd50bbf595c6fc1555bd7f9def5fe54bd7f60af5fd5fba83f86e965e6ba3641ae8c8f2b9e1776e553e5b8ab87ee1264eb7e0a36df8167b7c59a2cd56d1b307fdacc0fe2b2d07c6cad34fb2b48a6ca17ecb285682c91a10
theorem h1579_2 : d1579.checked b1579_2=true := by decide +kernel

def b1579_3 : List Nat := wordBlock 26 12 0xc865db720431cc80d6db1f141cc75c16f1c9069c723dd31c203fc7079571945ecc633997180941
theorem h1579_3 : d1579.checked b1579_3=true := by decide +kernel

def bad1579 : List Nat := ((b1579_0 ++ b1579_1) ++ (b1579_2 ++ b1579_3))
theorem ok1579 : d1579.checked bad1579=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1579_0 h1579_1) (PointBits.Chart.checked_append _ h1579_2 h1579_3))

def codes1581 : Array Nat := (wordBlock 8 60 0xe100e100e100e100e100e100e100e100e100e1000000000000000000e100e100e100e100e100e100e100e100e100e100e100e1000000000000000000 ++
      wordBlock 8 4 0xe100e100).toArray
def d1581 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 1 60 0xaaaaa00aaaaaa00 ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b1581_0 : List Nat := wordBlock 24 60 0x86f1ca85342f842bac840b8483b8d483b81083b7ae83b6ea8326f7832036832013830547828ecf828dda821e7481d33b81ae4a81ad5581acc281ac60813b408139567f9d9f7f78ae7f73b27f73507f71c87f71667f06077f02f57d2b887d1c387c1f5d7bfc877b59427b58e07b57587b56f67a76d37910e578699b76ce1574eec874ee9e74e75874ce7674a54d74a42773ea7d73c435732f1a732df4732cff732cce70e6816ed4716cda3a6ac1ed68ba7666aa78 ++
      wordBlock 24 40 0xa28756a149389f95db9f95c69f92239f72f09f68689f667e9ef7dc9eaca39eac109eab7d9eaaea9e87b29c74299c03ff99f6c799e9f497e98f9679de95dc57943f4993cf1f91c1e79052368fb4af8f4b398d97648d5ccf8d5ba98c301c8bedb48becf08bec8e8bebca8be4e38b30c988ff0288f50b87701b
theorem h1581_0 : d1581.checked b1581_0=true := by decide +kernel

def b1581_1 : List Nat := wordBlock 24 44 0xc73e86c71cd6c5eff2c50f9ec3e2bac30266c0f52ec0ecf3bee7f6bcdabebaef36bacd86b8c57cb8b506b6fcfbb6b844b4ab0cb35937b29dd4b0909caf3ec7ae8364acbae3ac762cac4900ac48ceaa55d0a97e18a8492aa82e5ea5b2b6a5b1c1a4d16da4ceefa4cebea4cdfaa4cdc9a46143a3ac93a2c1b7a2c186a2c0c2a2c091a2a222
theorem h1581_1 : d1581.checked b1581_1=true := by decide +kernel

def bad1581 : List Nat := (b1581_0 ++ b1581_1)
theorem ok1581 : d1581.checked bad1581=true :=
  (PointBits.Chart.checked_append _ h1581_0 h1581_1)

def codes1585 : Array Nat := (wordBlock 8 60 0xe100e100e100e100e100e100e100e100e100e100e100e147e100e147e100e100e100e100e100e100e100e100e100e100e100e100e100e147e100e147 ++
      wordBlock 8 4 0xe100e100).toArray
def d1585 : Chart :=
  let commands : Array Action := #[.directed (.low 2) (.high 2), .directed .zero (.low 5), .empty]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x666666666664646666666666666464 ++
      wordBlock 2 4 0x66).toArray.map (fun i => commands[i]!)⟩

def b1585_0 : List Nat := wordBlock 24 60 0x80c5897e47c57d96ea7d71667d46867ba47d786939776c31775c1d77555675ad11755ef9755565754ee57521867218ff6e0e116df3456dee876d9db66d61fd6d07756cf7f36ceca96b9bf76b45456b103f6b030b6aac556a673d6a57b96a5013698ebf697a7569693b69511d69061568f8af68ada76873d96811db67dec167cf6e679881677bcb670b3f66f5cf66d04b66c037669ab3664ccd6642156627496624396601c565d18965913900a490005c6d002e3a ++
      wordBlock 24 40 0xb0d4bdb07601ae025faaf10aaae5f0aae1baaa1ebba9ceb2a9ca28a6cea5a6cc75a47620a47093a46e78a26e67a26481a10b3ba0e34fa0e26196a615965b0d95dfc995c24d92ae7990c6c58e4baf8db59f8db2f18d653e8c5ea28a9c72860ef9860e0186009b85cbc785b8a685085d82fa2d82ecc782e05f
theorem h1585_0 : d1585.checked b1585_0=true := by decide +kernel

def b1585_1 : List Nat := wordBlock 24 20 0xc5b09ac5ab3ec41e75c39b89c2ef75c14b21c11ae5bf2ac5bcfb7bbcccc5b6cd80b6ca0eb6c04bb5c9bcb5c405b58f73b5865fb5177eb25887b1e54d
theorem h1585_1 : d1585.checked b1585_1=true := by decide +kernel

def bad1585 : List Nat := (b1585_0 ++ b1585_1)
theorem ok1585 : d1585.checked bad1585=true :=
  (PointBits.Chart.checked_append _ h1585_0 h1585_1)

def codes1587 : Array Nat := (wordBlock 8 60 0xe100e100e1000000e1000000e100e100e100e1000000000000000000e100e100e100e100e1000000e1000000e100e100e100e1000000000000000000 ++
      wordBlock 8 4 0xe100e100).toArray
def d1587 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 1 60 0xa88aa00aa88aa00 ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b1587_0 : List Nat := wordBlock 24 48 0xc50f9ec476afc42b45c398a9c1fbcac0fa5cbfc87ebf3301bd087dbad2b4baaa50ba1100b9ec0fb9a3b4b803c8b4cb03b4c2f9b18ecbb0dc06ae388cae12d7ac6dbfabe237a9efc8a9e262a8e92ca8ce63a87902a77266a3fad9a3d02ca384f3a1eda1a0711fa0610b9fb5bc91f2e58cf4b2860e2085c3c082faf37bca017761dc755f05752f1d6dfe2b6d681d6d077b
theorem h1587_0 : d1587.checked b1587_0=true := by decide +kernel

def bad1587 : List Nat := b1587_0
theorem ok1587 : d1587.checked bad1587=true :=
  h1587_0

def codes1597 : Array Nat := (wordBlock 8 60 0xe100e10000000000e100e10000000000e100e10000000000e100e10000000000e100e10000000000e100e10000000000e100e10000000000 ++
      wordBlock 8 4 0xe100e100).toArray
def d1597 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0xa0a0a0a0a0a0a0 ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b1597_0 : List Nat := wordBlock 24 48 0xc7aaadc7a861c71fb7c714ffc18613c18365bf022fbf0045b2ce72b2c916b149b3b1473687002486af2d86ae9a86ae0786ad7485b0cc85ae8085ae1e85abd27933ef7932fa79326779320578bd7478bc4e78b2bc78b19677db367275d27275a17274dd7274ac7078df7076f57073837071997006696a9aeb6a51396a4eed699f35697b0b69788e68e86c68d6ff68d515
theorem h1597_0 : d1597.checked b1597_0=true := by decide +kernel

def bad1597 : List Nat := b1597_0
theorem ok1597 : d1597.checked bad1597=true :=
  h1597_0

def codes1603 : Array Nat := (wordBlock 8 60 0xe10000000000e100e1000000e1000087e1000000e1000087e10000000000e100e10000000000e100e1000000e1000087e1000000e1000087e1000000 ++
      wordBlock 8 4 0xe100).toArray
def d1603 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 3) (.low 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x400440424042400440044042404240 ++
      wordBlock 2 4 0x4).toArray.map (fun i => commands[i]!)⟩

def b1603_0 : List Nat := wordBlock 24 27 0xc2396fc23165c20405bae5d8bacd57bacaa9b8161ab6babeb6b029b6b006aca977ac8889ac832dab08bda70ee0a709aea70984a300c5a0b97aa0b6e1a0b6cc94bd6a8e80b77e6ed103a85003a53403a07d
theorem h1603_0 : d1603.checked b1603_0=true := by decide +kernel

def bad1603 : List Nat := b1603_0
theorem ok1603 : d1603.checked bad1603=true :=
  h1603_0

def codes1605 : Array Nat := (wordBlock 8 60 0xe1000087e100e100e1000087e1000000e100e100e1000000e100e100e100e100e1000087e100e100e1000087e1000000e100e100e1000000e100e100 ++
      wordBlock 8 4 0xe100e100).toArray
def d1605 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 3) (.low 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x424442404440444442444240444044 ++
      wordBlock 2 4 0x44).toArray.map (fun i => commands[i]!)⟩

def b1605_0 : List Nat := wordBlock 24 60 0xbafda2baf2dcba9d7eb8da8ab8cfd2b80087b404a8b3cc3fb3c991b3c1eab34ee0b2cb61b0cc84b0c47ab0bf1eb0bd96b0bd65b0bca1b0bc70ada8cdacd65dacd648acd393ab74e9ab6f8dab48e3aac1c1a5984ca5931ea58d94a572f2a4fa62a4f7b4a46731a2d5d09e74ee9e71af9e6f929e62419748dc97438e9736ab972eb6970bab970904901df388da4281993c8193df7a52d97319db7317306bd8d56bd0cd6b6d766b223b6a087e0217260115a30095a2 ++
      wordBlock 24 24 0xc81de5c716e7c6a2e9c6a03bc69831c693cac69368c692d5c691e0c4015ac2498ec24987c24424c185e5c08b27c08879c085cbc07ee7c07e54c07dc1c07d2ebffb68bb5c22bafdb0
theorem h1605_0 : d1605.checked b1605_0=true := by decide +kernel

def bad1605 : List Nat := b1605_0
theorem ok1605 : d1605.checked bad1605=true :=
  h1605_0

def codes1787 : Array Nat := (wordBlock 8 60 0xa143a14300000000a143a14300000000000000000000000000000000a143a143a143a14300000000a143a14300000000000000000000000000000000 ++
      wordBlock 8 4 0xa143a143).toArray
def d1787 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1), .directed .zero (.low 4)]
  ⟨[.tip,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 2 60 0x990099000000009999009900000000 ++
      wordBlock 2 4 0x99).toArray.map (fun i => commands[i]!)⟩

def b1787_0 : List Nat := wordBlock 23 60 0x4f10969e20f4dc4929b891e3671826ce2e8d8efa9b1dee36211e6c4220d803d9b00741cb70e396dc8682358d046419d33e33a66065a038cb4001932ae326508645ea8c8bce18fcde31f9a0613248c264215eeda2bdd7c557908aaf1a154e122a9bec54f7f8a9ef114fdae29fb24537618a6eb50f77c41eeefc36eb506dd4e0db5941b6a9c366ab06cd3a0d1a0c1a33a833fd0067f840cc9a81992e00e09781c11a02dd6c05ba4c0a710814e1a ++
      wordBlock 23 40 0x9db3413b661272dd74e5b929ca765394e3e705a54e0b2e9c0681380c9204ff7409fd280ef7901de8202bca4057787fade8ff5b61fe7753fcece70846ae108b9c1106b82206703406e067f1c0505b809f66ef276dde4d1bb493b769205001c2a0034d3ef05a7ddfd4f60fa9ec1bd3d18ba7a309
theorem h1787_0 : d1787.checked b1787_0=true := by decide +kernel

def b1787_1 : List Nat := wordBlock 24 60 0x946df4946ddf94608e94607993cd2c93cd1793c52293c50d92ee3192ee07928856928848927da5927d7b926d8a926d7c92602492601692501092500291bf5c91bf4e8454008453f284393484392684039c84038e83f63d83f61383db6a83db5c83ce0483cdf67bf7587bf7517be7447be73d7ba6f47ba6ed7b998e7b99877b7ec27b7ebb7b6e997b6e8460fa6b60fa5d60df9f60df9160aa0760a9f9609caf609ca86081d56081c760746f6074614efc764efc5a ++
      wordBlock 24 40 0xb647cdb647b8b591aab591a3b58c39b58c24b57182b5717bb4f0e2b4f0dbb4e8d8b4e8d1b4a07eb4a077af6998af698aaec8d0aec8c2aeb8bcaeb8aeae786cae785eae6b06ae6af8a31ae0a31acba30014a2ffffa2f2aea2f299a2e29aa2e285a251e6a251d1a249d5a249b297792d977903949626949611
theorem h1787_1 : d1787.checked b1787_1=true := by decide +kernel

def b1787_2 : List Nat := wordBlock 24 28 0xc84919c848f6c3759cc37595c32538c32531c31d2ec31d27c2fd06c2fcffc2ecf2c2ecebc039bdc0399abf5b5abf5b45bf58a5bf5882bf4b46bf4b31bf0af6bf0ae1befd90befd7bbee2c4bee2afb809fdb809e8
theorem h1787_2 : d1787.checked b1787_2=true := by decide +kernel

def bad1787 : List Nat := (b1787_0 ++ (b1787_1 ++ b1787_2))
theorem ok1787 : d1787.checked bad1787=true :=
  (PointBits.Chart.checked_append _ h1787_0 (PointBits.Chart.checked_append _ h1787_1 h1787_2))

end Seven.GateBits.Sparsealpha1betaPlan35
