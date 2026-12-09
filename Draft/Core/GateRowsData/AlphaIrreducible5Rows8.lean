module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible5Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible5Rows8

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0x5ae92ba4a5496ce2da25e88da626d15234b5316d1427495a32d326cacda22cbc69b134cacb5965734c8b231a4334e86aa534326a94e34b2161a74b039a0b3468a14950534326e8d319274e5034a10e11a428699aa5454aca961e3456698cdd5a61e4d1c9d79431a963851d0b3a61accf5 ++
      wordBlock 15 19 0x5474b811b5c4de2a64d6222d5c86cd2a06578cdaa2ccc69cd3572c8d96273474ac2979a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible5Modes.m631.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨1,
      wordBlock 15 60 0x2e9c6a30da61b634d9c9bc946829105234a6416a62d955b59087a13a43a096992d8e642cd959b5869ad4502cb4596b0c3a699146028ea5340b231662348669d138f28885340b216188431e9a3499c93a728435858b18a11a4cac2a205654b0f171e34566eb130f275e52c70b221834aac ++
      wordBlock 15 21 0x42e84dad2d71454171652870a1217042f0943933894642d74841c5214a4414c82b405b38b791706⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible5Modes.m631.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨3,
      wordBlock 15 60 0x36b29919368a8d05220a46966aad4c5b590b425a64d629b4536b0a28165a2cbc9a661844d3228c05918d54a6864d529c794d12c8586210c7a6394d1a2f226865339295a58c4b58a14342f495993354a8815912e3c6ea4dd6268e4eb2a1814b12c3558e50a3a167430694532aa661accf4 ++
      wordBlock 15 19 0x5b88dba2c1d35d85c58dcc9ba14e94a109428176235e92e44a1a94c82de45c18d661b4c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible5Modes.m631.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨7,
      wordBlock 15 60 0x51a0a4414a42990588ab6b2168436087412a0e5accb6398c532166cacdac28aa5978d3628a3596b0c3a595cd3228c051d4a6816462cc469d0d5626a94e349c7944429a0590ab2316794310863d0d22581cbac98e93468b88ac6299585640aca971e5106a5814b1ac7485910c1a555caac ++
      wordBlock 15 18 0x14cc42e886e056a14ac42f029905520ad016ce2de45c18d461b5936c69b393792711⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible5Modes.m631.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨8,
      wordBlock 15 60 0x4da29bc9388a9035290b3556d12dac843d0d82541cad1990b358a6d14dac5140a28d65ac30896532caca6894d52eb46aa534326a94e32a221455ac8559e90c421a64b03962250a4ad497112f2268656b142f494332b30ac896192e326eb130ca68e5106a5894b1c28e95532c6661accf4 ++
      wordBlock 15 29 0x158152312e84aa81b994ee4a50d4a84ce299d85a18bb14d5a282a5e64bcd2d725ae850d4a4414a92a905b38b791acc36066d30dac9b63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible5Modes.m631.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨10,
      wordBlock 15 60 0x5a98b6561b04a8396992d665b1cba3983536566d11a6c5140a28e594cb2b9a6534d4b231a4334e86aad354a71a5156a68e188434e96232eae63a4d059a345414b191711363298c93a72843585930b0a8a95952c345878b8c971a34c66ead3af28635106a58161aac7485112aae61a4c35 ++
      wordBlock 15 30 0x1459c3509b0b0cc258597aa3706a64e1a34daa34e69a04a9495852e649d454a8295885412a2e55195605ae85220a54974e2f446c0cdaca646⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible5Modes.m631.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨14,
      wordBlock 15 60 0x7206e469d0cbb4ca03d50a6a42d4a9b859746aed1602bc469891b13a66a9cda2c33986ab9637456eb46842d14ea2c75656e1a5c35ba99810f0cae1a3c59d987b3d131ab7086e98ddd1d0f5aa0b7356e8ae15ec50d9a3b3a73043610ae689d54bbaba0875346e3a5cf5c10b8d3338d675e ++
      wordBlock 15 8 0x704550471063993a99b8d99c193035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible5Modes.m631.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨15,
      wordBlock 15 60 0xbab99c5b3315d32603ce46a815dc2cb95980af11a62acc62199cb37930ce620ce321c7939637457453a8b1d590b86975330236195c5918b3b1c8661e60eae10dcc83a63751941d6a22d4c8b8c5857b183674e608cc215c3139a07558eeb2822d4d0aa2171d6e796288c5198e8338d675e ++
      wordBlock 15 2 0x28a9dd02⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible5Modes.m631.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨17,
      wordBlock 15 60 0x611cc479c88391a72b4e865da63b59772350a6a42d5a9c06b8bd318866a9cda39bcb3b138e075d975d31c6679a7190e3c9cb13a2975a2ebd28435559ab2370d6ea66046c759986730f67a2a1eb447aa645c62b9ab847b1436306cd1cc215c3039a27553411aa885c72bac58a3b38d6791 ++
      wordBlock 15 1 0x3035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible5Modes.m631.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨21,
      wordBlock 15 60 0x74d974cb34cb1957234e9d1db1d0cea90b52a6e8d5d95bb59858f1236274cd539b3b37938e2aaa38e31c6438f2a10b458eaacd560c08d86571c863ac60eac2adc41ba8ca0eb447aa22d4c8b8c582af1836711610ae181c6839a07556eeb282354d0aa215522e3ae103c5118d231d0671e ++
      wordBlock 15 6 0x1c2d5529c568ec46e466662⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible5Modes.m631.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨22,
      wordBlock 15 60 0x7220e865dc8d01ea06b50a6a4454a9b999768aed6601ec2c78bd318838e275d95542eba679a619cc355881b8f27452eb45d7a5085a10d458eaacd591b86b8b331d66619cc3d9e89855b883b9ab8a1b1b0668ece22c21987abaab7598eeb2881d548b9e9758b042e103c5118d2338ce791 ++
      wordBlock 15 5 0x62a877435405c51e69e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible5Modes.m631.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨24,
      wordBlock 15 60 0x632ae069c4439107234ec65da63b59a03d418e855d488a9535466e165d1abb45858f11a6246c4e98c4331966a9aaa0e581cb1ba2b7459453aaacd560ab2b70d6ea66043c32b868f30d67a26156e10dc41d505c2bd8d83388b0466106e18dd54bbaba08d440ee3a6083c5118d3338ce71a ++
      wordBlock 15 12 0xa94171131546702a82aea2e839dc6cc68cec471163035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible5Modes.m631.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨0,
      wordBlock 15 60 0x982b308caac968551e4b40e1d64a46282a6999346a823841d344ca5496d1359c6d30db1a6ce4da29e55415a91a5b45087a13a4b4c990b358e6cacda22cbc69b134cacb5965734c8b231a4634e89a15354ac8559e52c0e681cd1a2c6a687931a95952c3c6eb13aca963586b0b3a515ccf2 ++
      wordBlock 15 46 0xa70a98a86a86951350cd0a2dd26d0d3632d9a96e93614bcead7395dc53a4b7897852f4a6d71378a99a5a86b52d6d54374958d2b5a5ae4daa28cc5544b33288d51c4b236189c38c962650b8d071a234c1ca05540ec233⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible5Modes.m633.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨1,
      wordBlock 15 60 0x34bcb2a16ba420e286a5214b6716f22f446b38d819b4c36c69b3937927105b2ab6b21b1c3a296992d8e6cacdac28a059794502cb586112caca3014742cc06918d3a271a5110a689642ac8886210c6a1a64bac98e856b140f2846850b0bca50f15102b2a5878b8d286058e90b3a181ca2b ++
      wordBlock 15 49 0x28ee5a88b274bc52c685aa85570aba1b434d8c9c0a6224d8528d0a2625771b5c518ca3594cd2d5c5b4b0aa21ba4ac695ac9a62185cd304d50a38a195ca6c9a305614ac617082e6498393382c6c856aa3ca1ca9415288851b0b28179a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible5Modes.m633.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨3,
      wordBlock 15 60 0x95d250d4a4294a9299c5a20b67174c2f445eb0da61b594d9c9bc938827955234b5656d12dac843d091a13043a296992d666d11a6c51410c20a68975934e89a154442cf286212eb263a4d1a2e206c68dd12674503ca11a1794ca999a25118aca971a375898793aca86058e90a221674aa9 ++
      wordBlock 15 51 0x50954c1166886605ad4b81178535c46d85407282e96c335466ca269828bc5544d222c8159333408a07142e2b0a5c20b99178c373498393a8a77450a0b1b16a8ad61858d2b8a6714ce935e4a33a6a64d59282a5940bcd26b55ae9083a1814332⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible5Modes.m633.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨7,
      wordBlock 15 60 0x2d9c5bc8d441b5936c69b3937927105056a345481a91a5b2ab6b2123427487452d665b1cc609b2b36b0a28165e5140b2d61844b2b28c051d0a68964635529c69454a9a2590ab222188431a86992c0e63a142b2a0656b0b88284652b2b18211ac28585e52a20aca971a52c6b1d21674aa9 ++
      wordBlock 15 44 0x35026d0d363270298893614d3426989a605544d3826a851c50e3268c152b2b0a5630b84285e52a30ad616342e295405564ab1a8ce51e50e54a0a946c2ca059c0bcd28235940b2a16ba420e96112c60a42954c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible5Modes.m633.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨8,
      wordBlock 15 60 0x2f586a20d819b4c36c6991936726d14de49e55415a8d15206a4416d12dac95a32bca5a64da29b585140b2f1a6c51412caca3016462eb29aa538d28885152b3ca581cbac2856540cb1a9795374498d53a62959951132a666894462b2a59d0b8d1a603758a1814b1ac7494572aa658d4cf2 ++
      wordBlock 15 48 0x96612d0e6c628982d6a5c08bc29ae294672a065c64c81999535466ca4b329a0535d0a9595852c2a5e30dc61b9a4c2a9dd14a1ac6c5aa3288e5504ae299c533a4b42cd4c9ab25055411a88151332ba658414882d9c5b44b7917a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible5Modes.m633.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨10,
      wordBlock 15 60 0x2ab26b45411c20e961134aca441ace36986d64db1a83551a2a40d488291a532ab65610f424686c72982568cb4c96b32d8e642cd959b445140d3628a0596b2cae699146029a26918d3a28885152a6896794bac9a073468a159503343ca565615ad632a20a181442ac35859d0c0e554ccf2 ++
      wordBlock 15 52 0x2ae6a62a1aa4b542a60a02d460cb3050b12a6257094f13686a3a61ca4d8528d0a2616b9caee2a30a1c14c2a99a5b550b5a1ba4c1d9b5469a145294702aa26940d74a8b551c4b236189c38c2a106e3140ea94352a2b056119c2c695332a8260acce2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible5Modes.m633.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨14,
      wordBlock 15 60 0xc456e9b2e9966997206e469d0f3a4674e8ed31db1d1aca90b52a6e15dd03ba357656ed160f2c48d98d7342e6a9cd9d9b4586730d16206e3c9d15d085a299458eaacdc35c08d86570d163accc3cc2a5c42b995a0e9511aa67611ac2b38c0f1b1b0f27344eeb28acd4d1b9e586b31a66759 ++
      wordBlock 15 26 0x2a2f6266c656ebbaeb9e79d7046e329d635415aac3750f1076394cf0ac2d5ccd3a66a0bd53a6e89e12bc6e99a35c1ad41e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible5Modes.m633.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨15,
      wordBlock 15 60 0x7140e319d36515ca2e9514180f302b703ce221c88391a74e8ed31db1d01ea057433a8d65485a911765700f6074c299858f130631acd9ce38a8a1dd74c718c339881b8ce71e4e8aeacadc35c08d8e571d667a260e8e11ae305d10c50b8c0f1b1e688ce20e689dd65046aa9971d3144671a ++
      wordBlock 15 27 0x19ba9cc155a575cce40aa545da5cd419b598a1bad6a82b72d6eae60c674bd5112a845c50b8d985d315ae374b90b7223115e660⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible5Modes.m633.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨17,
      wordBlock 15 60 0x603cc0d5c4439107234e9d1d8d3b4c76b340d6854d0cea90b746aed15dacc03d80d71236260c5e58c6b31ae674cd539b4586338e275d355470c2e79a619cc345c6738f275a2ebca842d559ab2b7532eace046cc3d9eb1854bba2a88d533ae68e159ce20c119842b860775971d2e7963a2 ++
      wordBlock 15 22 0x1d995415c18d883b1d5385070bcee31dcd6302cea39dd2a0f54357140e319d363ae2ba6575871846699⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible5Modes.m633.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨21,
      wordBlock 15 60 0xc43d9919c635450aa878c231c2b81e7110e2a5c81b91072b2ed8ea15d460a8e95216a4455acbb2b88d71236260c4e98bcb188631acd9ce389d74d551bae98e333cd38ce71e4e8add68d559aac770d6ea66395c759987b3d138467511540ee306285cd119c41c68baa9aa9971d31d1671a ++
      wordBlock 15 30 0x1c38394375035462ac2dc44c5518b1b381382375e35056e5add5cc41d997b3d538997532ea82a365508b8d98a8319967327056ec0ea1adc85⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible5Modes.m633.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨22,
      wordBlock 15 60 0x74d8eb8aaa1d54bba65758734ce78c603cc0d58cab9037220e565d3a3b4c76b3407a81ad0a9a8575182a42d488ba35768b01ae635cce99bc9d74d551c30b9e69868b9637456eb46842d559aac77567023661ecf459eb1d303a88aa0782a70ace74c610aeaa5dd65046aa2171d2e796795 ++
      wordBlock 15 30 0x332a3ac274b99c2a846e66c72879855c11d185c18cc2d5c2838817718ee6aa74d508aa579a373996751cee8ec4306760d1cc8cc3a5878b8a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible5Modes.m633.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨24,
      wordBlock 15 60 0xba64c655c4439107234e565d0f3a4674e8ed65db1d01ea35950aea305488b857746aed1601ec0e9891b13a30c675d386171c630ce6206e3c9d15bad1a299458eaacd563b86b811b0cae1a2c59d8eb1c42b99574c0ea2283a50f2aa07846b181e36370c0e689dd65046a9a3840f0d6634c ++
      wordBlock 15 20 0x74678d71c11dcb5c41d8e51c283b8ca0bd41b2a845d13c257721710f622b7140e9b2a28554b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible5Modes.m633.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨0,
      wordBlock 15 60 0xbb5b806f1206264cc6d99db37b15002b5a5c48d0d9b1b374898d93a4a84052b6b19183b30ad635ae101c40399274c8ea25dd2428085ed2a26616d076a1ed446ea2054c9aa017192e6960adc2378a031806364cd139c4b3a494402cec9a254402cad71a4eb261804d12aa9375931d26792 ++
      wordBlock 15 47 0x5b44b791b4c36c69b39368ada25b5909d25a64b599b2b3688a5696c92dec6b24da49b5b4deca349489291b5324b3496c92da45b5ae449d0dbb1b76b709da5324b5b96c92e926b24da49b5b406e81b5480a91370b6e56dd92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible5Modes.m652.check models[1]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 15 60 0xc05b89031326636cced9b4b37b142d2a005c48d0d9b1b4c6c99d940da84052b6b0b56323076615ac6b5c2038807324e991d44bba4846d0a0217b4a1b951330b683b50f6a2375102a64d500b8c9734ae8960adc237856f1406300c6c99a273896749288059d9344acad7593456eaa4dd64 ++
      wordBlock 15 54 0xa8417322f226e8d3a8a85058d8b58a1504a9995993354a229a634d1ca20e1834d152d9c5b44b791b4c36b26d8d36726f25b2ab6896d64b4c96b32d8e6cacdac2da46b24da49b644d92b3496c92da45b5b2d266b24d929b4936b680dd036b85b7692ed6e01b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible5Modes.m658.check models[1]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span631 : AlphaIrreducible5Modes.m631.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11)))))

theorem span633 : AlphaIrreducible5Modes.m633.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input14 (by decide +kernel) h14))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input17 (by decide +kernel) h17)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input18 (by decide +kernel) h18).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input20 (by decide +kernel) h20))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input21 (by decide +kernel) h21).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input23 (by decide +kernel) h23)))))

theorem span652 : AlphaIrreducible5Modes.m652.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input24 (by decide +kernel) h24)

theorem span658 : AlphaIrreducible5Modes.m658.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input25 (by decide +kernel) h25)


end Seven.GateBits.AlphaIrreducible5Rows8
