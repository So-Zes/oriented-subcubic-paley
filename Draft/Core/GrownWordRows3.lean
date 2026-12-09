module

public import Draft.Core.GrownWordWitness

@[expose] public section

/-!
# Enlarged-square witnesses for square words, group 4 of 4

The seven assignments in a row handle the long state and the six
possible source pairs of an alternating square.
-/

namespace Seven.GrownWord

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨212,0,1,false,false,0x11a216c0d540586295010d8781a81205cd420819d28902b853001⟩
private theorem c0 : decide r0.valid = true := by decide +kernel
private def r1 : Entry := ⟨212,0,1,false,true,0x116316c0398c586297310d8d0d081235501208d2a70902b06a001⟩
private theorem c1 : decide r1.valid = true := by decide +kernel
private def r2 : Entry := ⟨212,0,1,true,false,0x3270d6c057195861ac650d8b314c1203993208d2a2c901e2a6001⟩
private theorem c2 : decide r2.valid = true := by decide +kernel
private def r3 : Entry := ⟨212,0,1,true,true,0xe11d6c05714d8619a8b0d8781cc12230b320880acc903509c001⟩
private theorem c3 : decide r3.valid = true := by decide +kernel
private def r4 : Entry := ⟨212,2,3,false,false,0x329446c04258586039540d88132812204ea20880ba8903550a001⟩
private theorem c4 : decide r4.valid = true := by decide +kernel
private def r5 : Entry := ⟨212,2,3,false,true,0x39546c0425c5861095c0d8813a81206761208a5308900852a001⟩
private theorem c5 : decide r5.valid = true := by decide +kernel
private def r6 : Entry := ⟨212,2,3,true,false,0x2c2c16c00e59586109610d82165012294d32080e5509029513001⟩
private theorem c6 : decide r6.valid = true := by decide +kernel
private def r7 : Entry := ⟨212,2,3,true,true,0x202f16c0ca52d86109710d8c9d7012294f3208ca5109029533001⟩
private theorem c7 : decide r7.valid = true := by decide +kernel
private def r8 : Entry := ⟨215,1,0,false,false,0xe4216c054851861aa540d87a94c120578a20881a84902bd2a001⟩
private theorem c8 : decide r8.valid = true := by decide +kernel
private def r9 : Entry := ⟨215,1,0,false,true,0x32b316c0d6261861e4580d8b19a812058ea20881ac490356a1001⟩
private theorem c9 : decide r9.valid = true := by decide +kernel
private def r10 : Entry := ⟨215,1,0,true,false,0x1180b6c0390858629d0a0d87a9501223214208d054c901ea53001⟩
private theorem c10 : decide r10.valid = true := by decide +kernel
private def r11 : Entry := ⟨215,1,0,true,true,0x32b336c0d5ac58632b310d8b11601235898208d05cc90358b3001⟩
private theorem c11 : decide r11.valid = true := by decide +kernel
private def r12 : Entry := ⟨215,2,3,false,false,0x1a3846c0b0305863414d0d882b281220aea208a634c903530a001⟩
private theorem c12 : decide r12.valid = true := by decide +kernel
private def r13 : Entry := ⟨215,2,3,false,true,0x35546c0b03c5863215c0d882ba81234541208a6308903231c001⟩
private theorem c13 : decide r13.valid = true := by decide +kernel
private def r14 : Entry := ⟨215,2,3,true,false,0x345416c04459586068e10d80d5501206ad32080d550902220b001⟩
private theorem c14 : decide r14.valid = true := by decide +kernel
private def r15 : Entry := ⟨215,2,3,true,true,0x58ca6c08832d862c0f10d821e701222af320868e109022233001⟩
private theorem c15 : decide r15.valid = true := by decide +kernel
private def r16 : Entry := ⟨216,3,2,false,false,0x314e86c062551860b9420d885d76122858a2082e5a8902858a001⟩
private theorem c16 : decide r16.valid = true := by decide +kernel
private def r17 : Entry := ⟨216,3,2,false,true,0x1c3706c0aa661862898a0d899d04120d4f32083530890255b1001⟩
private theorem c17 : decide r17.valid = true := by decide +kernel
private def r18 : Entry := ⟨216,3,2,true,false,0x263416c0a262986189650d8c134c1221756208c5360901850d001⟩
private theorem c18 : decide r18.valid = true := by decide +kernel
private def r19 : Entry := ⟨216,3,2,true,true,0x255b16c02e5a98614b8b0d8353cc12314d820870dc0902159d001⟩
private theorem c19 : decide r19.valid = true := by decide +kernel
private def r20 : Entry := ⟨219,3,0,false,false,0x2a20aac07605186318210d811a84122e40a208b9028900d8ea001⟩
private theorem c20 : decide r20.valid = true := by decide +kernel
private def r21 : Entry := ⟨219,3,0,false,true,0x2e8986c0ba26186018b10d811ac4120d6b3208111a89026541001⟩
private theorem c21 : decide r21.valid = true := by decide +kernel
private def r22 : Entry := ⟨219,3,0,true,false,0x318216c0ba029863180b0d85ac2c122e416208710509033213001⟩
private theorem c22 : decide r22.valid = true := by decide +kernel
private def r23 : Entry := ⟨219,3,0,true,true,0x18b16c0363a98616b330d85accc1233458208ba260900d8b3001⟩
private theorem c23 : decide r23.valid = true := by decide +kernel
private def r24 : Entry := ⟨226,0,1,false,false,0x310a16c035c0986310a10d8a1ca812252ea20811384901d98a001⟩
private theorem c24 : decide r24.valid = true := by decide +kernel
private def r25 : Entry := ⟨226,0,1,false,true,0x319716c05a5c5862e4f10d862a041226a81208c2ac4901d9aa001⟩
private theorem c25 : decide r25.valid = true := by decide +kernel
private def r26 : Entry := ⟨226,0,1,true,false,0x3110b6c03589586310a50d8716741226a132089a84c9033354001⟩
private theorem c26 : decide r26.valid = true := by decide +kernel
private def r27 : Entry := ⟨226,0,1,true,true,0xaa336c02f02d863110b0d8b94cc1226a332089a8cc9033298001⟩
private theorem c27 : decide r27.valid = true := by decide +kernel
private def r28 : Entry := ⟨226,3,2,false,false,0x13c446c06315186332810d876150122e84a208c2a4c9030aa1001⟩
private theorem c28 : decide r28.valid = true := by decide +kernel
private def r29 : Entry := ⟨226,3,2,false,true,0x18c546c0b946186252b10d8ba108121407320835c089004771001⟩
private theorem c29 : decide r29.valid = true := by decide +kernel
private def r30 : Entry := ⟨226,3,2,true,false,0x26a816c0cca858618c650d8c424c121d854208631509030a8b001⟩
private theorem c30 : decide r30.valid = true := by decide +kernel
private def r31 : Entry := ⟨226,3,2,true,true,0x28c4a6c094ac58618c4d0d8501cc122a0582084f1109014773001⟩
private theorem c31 : decide r31.valid = true := by decide +kernel
private def r32 : Entry := ⟨228,2,1,false,false,0x23094ac0d2a05862b8680d8a5ca812202aa208d4228901e0a1001⟩
private theorem c32 : decide r32.valid = true := by decide +kernel
private def r33 : Entry := ⟨228,2,1,false,true,0x15c586c0421c5862b8700d866a081234a8120880aa89034ab1001⟩
private theorem c33 : decide r33.valid = true := by decide +kernel
private def r34 : Entry := ⟨228,2,1,true,false,0xe1216c054199862cc410d878a60123429d2088c250901e08b001⟩
private theorem c34 : decide r34.valid = true := by decide +kernel
private def r35 : Entry := ⟨228,2,1,true,true,0x108716c03842d8634ab10d8ae1c012230a5208d54609019ab3001⟩
private theorem c35 : decide r35.valid = true := by decide +kernel
private def r36 : Entry := ⟨235,1,0,false,false,0xa1616c035a3586310d40d8c2b28122654b208c2b28903322a001⟩
private theorem c36 : decide r36.valid = true := by decide +kernel
private def r37 : Entry := ⟨235,1,0,false,true,0x318316c05ac61862e41c0d8710cc123322a20899570902e881001⟩
private theorem c37 : decide r37.valid = true := by decide +kernel
private def r38 : Entry := ⟨235,1,0,true,false,0x318cd6c02f585862a1a10d8a1e5012257942089952c901d313001⟩
private theorem c38 : decide r38.valid = true := by decide +kernel
private def r39 : Entry := ⟨235,1,0,true,true,0x3181d6c0363c586318310d862c6012257a8208111cc9033233001⟩
private theorem c39 : decide r39.valid = true := by decide +kernel
private def r40 : Entry := ⟨235,3,2,false,false,0x16b046c00725186334410d8062a8122e88a208119a89030ae1001⟩
private theorem c40 : decide r40.valid = true := by decide +kernel
private def r41 : Entry := ⟨235,3,2,false,true,0x1c946c0cd1a186044710d83620812018aa20835a0890046b1001⟩
private theorem c41 : decide r41.valid = true := by decide +kernel
private def r42 : Entry := ⟨235,3,2,true,false,0x256416c0cd185860bca50d83624c1201894208072509030acb001⟩
private theorem c42 : decide r42.valid = true := by decide +kernel
private def r43 : Entry := ⟨235,3,2,true,true,0x46716c0111c5862644d0d8362cc122e8982085ac10900d6b3001⟩
private theorem c43 : decide r43.valid = true := by decide +kernel
private def r44 : Entry := ⟨237,2,3,false,false,0x23a686c0b3205861e3288d81722812088aa20866ca890066a1001⟩
private theorem c44 : decide r44.valid = true := by decide +kernel
private def r45 : Entry := ⟨237,2,3,false,true,0x23a706c0811c586354580d8222a8122cc81208a5a08902ccb1001⟩
private theorem c45 : decide r45.valid = true := by decide +kernel
private def r46 : Entry := ⟨237,2,3,true,false,0x34a416c01519986103210d822250120cc9d20839a60900668b001⟩
private theorem c46 : decide r46.valid = true := by decide +kernel
private def r47 : Entry := ⟨237,2,3,true,true,0x2ccb16c018c2d86204710d85746012038a52088e9c090296b3001⟩
private theorem c47 : decide r47.valid = true := by decide +kernel
private def r48 : Entry := ⟨240,0,1,false,false,0xa6216c05980586317010d8621a8122662a20899884901d04a001⟩
private theorem c48 : decide r48.valid = true := by decide +kernel
private def r49 : Entry := ⟨240,0,1,false,true,0x315316c02e8c586315310d8b9c041226601208c14c4903396a001⟩
private theorem c49 : decide r49.valid = true := by decide +kernel
private def r50 : Entry := ⟨240,0,1,true,false,0x1604b6c04c195862e0650d8b814c12330932089822c9033094001⟩
private theorem c50 : decide r50.valid = true := by decide +kernel
private def r51 : Entry := ⟨240,0,1,true,true,0x31ab36c04c12d862e04b0d8621cc1233ab320812ecc902e2d8001⟩
private theorem c51 : decide r51.valid = true := by decide +kernel
private def r52 : Entry := ⟨240,2,3,false,false,0x25ce86c0a0b0586282d40d8973281225cea208973a89016621001⟩
private theorem c52 : decide r52.valid = true := by decide +kernel
private def r53 : Entry := ⟨240,2,3,false,true,0x25cf06c0a0bc586163580d8973a81230941208c5d089016631001⟩
private theorem c53 : decide r53.valid = true := by decide +kernel
private def r54 : Entry := ⟨240,2,3,true,false,0x1cb816c010b9586042e10d80b3501202cd320859d60902160b001⟩
private theorem c54 : decide r54.valid = true := by decide +kernel
private def r55 : Entry := ⟨240,2,3,true,true,0x167716c098b2d86282f10d84e560122acf3208973c09021633001⟩
private theorem c55 : decide r55.valid = true := by decide +kernel
private def r56 : Entry := ⟨241,0,1,false,false,0xa7a16c02ec058631b010d8b99a8122622a20813528903314a001⟩
private theorem c56 : decide r56.valid = true := by decide +kernel
private def r57 : Entry := ⟨241,0,1,false,true,0xa8316c0350c58631b310d8b99081233b01208988a8902e66a001⟩
private theorem c57 : decide r57.valid = true := by decide +kernel
private def r58 : Entry := ⟨241,0,1,true,false,0xad0d6c059995862a6650d87294c1233b16208c222c902e0d4001⟩
private theorem c58 : decide r58.valid = true := by decide +kernel
private def r59 : Entry := ⟨241,0,1,true,true,0xad1d6c0ce22d862e0cd0d8611cc12338b3208c22cc901dc9c001⟩
private theorem c59 : decide r59.valid = true := by decide +kernel
private def r60 : Entry := ⟨242,1,2,false,false,0x169416c0c1d51862e4c40d8ccda812044cb208ccda8902a121001⟩
private theorem c60 : decide r60.valid = true := by decide +kernel
private def r61 : Entry := ⟨242,1,2,false,true,0xd9b16c02ae6186307540d8ccd08123336a20894b08902a131001⟩
private theorem c61 : decide r61.valid = true := by decide +kernel
private def r62 : Entry := ⟨242,1,2,true,false,0x133656c0c6559861d9810d8c1d50123075420894b4c902e50b001⟩
private theorem c62 : decide r62.valid = true := by decide +kernel
private def r63 : Entry := ⟨242,1,2,true,true,0x3074d6c0366c5861d9b10d8b93101201cd820808bcc901c5b3001⟩
private theorem c63 : decide r63.valid = true := by decide +kernel
private def r64 : Entry := ⟨244,2,3,false,false,0x327446c0b0b0586085940d81732812089aa20866ea89003b94001⟩
private theorem c64 : decide r64.valid = true := by decide +kernel
private def r65 : Entry := ⟨244,2,3,false,true,0x3b946c080bc5861035c0d8226a8122ccc120866e089019baa001⟩
private theorem c65 : decide r65.valid = true := by decide +kernel
private def r66 : Entry := ⟨244,2,3,true,false,0x2ccc16c06569586062e10d80e550122ccd62080ee50902260b001⟩
private theorem c66 : decide r66.valid = true := by decide +kernel
private def r67 : Entry := ⟨244,2,3,true,true,0x2ccf16c018b2d86202f10d8425701222cf3208c9d109011633001⟩
private theorem c67 : decide r67.valid = true := by decide +kernel
private def r68 : Entry := ⟨247,0,3,false,false,0x32b016c0acc05861a3a10d8d0528120e82a2087a9a89003d4a001⟩
private theorem c68 : decide r68.valid = true := by decide +kernel
private def r69 : Entry := ⟨247,0,3,false,true,0x29d316c08c8c586222310d83a0a8122bd01208b1908901ea6a001⟩
private theorem c69 : decide r69.valid = true := by decide +kernel
private def r70 : Entry := ⟨247,0,3,true,false,0x1aa656c079195863230d0d88322c122bd16208b194c9006ad4001⟩
private theorem c70 : decide r70.valid = true := by decide +kernel
private def r71 : Entry := ⟨247,0,3,true,true,0x22acd6c08f22d863231d0d8832cc1223cb3208419cc903569c001⟩
private theorem c71 : decide r71.valid = true := by decide +kernel
private def r72 : Entry := ⟨248,3,0,false,false,0x2c546c07705186314e10d8a2628121310b208b9828900dcea001⟩
private theorem c72 : decide r72.valid = true := by decide +kernel
private def r73 : Entry := ⟨248,3,0,false,true,0x2c5c6c0b8a6186015310d8131a8120dcea208131a89026741001⟩
private theorem c73 : decide r73.valid = true := by decide +kernel
private def r74 : Entry := ⟨248,3,0,true,false,0x316216c097159862158d0d85842c121dc14208728509033a13001⟩
private theorem c74 : decide r74.valid = true := by decide +kernel
private def r75 : Entry := ⟨248,3,0,true,true,0x1ab16c098dc5862159d0d8584cc123305820813170900bab3001⟩
private theorem c75 : decide r75.valid = true := by decide +kernel
private def r76 : Entry := ⟨251,3,2,false,false,0x16ac46c06355186265410d82f5a812140cb2082f5a89002b21001⟩
private theorem c76 : decide r76.valid = true := by decide +kernel
private def r77 : Entry := ⟨251,3,2,false,true,0x18d546c0a8e6186253b10d836308120bd6a2082f5089002b31001⟩
private theorem c77 : decide r77.valid = true := by decide +kernel
private def r78 : Entry := ⟨251,3,2,true,false,0x257816c087559860b5650d8c434c1218d54208635509016b0b001⟩
private theorem c78 : decide r78.valid = true := by decide +kernel
private def r79 : Entry := ⟨251,3,2,true,true,0x257b16c094ec5861c54d0d8283cc12310d82085ab1090147b3001⟩
private theorem c79 : decide r79.valid = true := by decide +kernel
private def r80 : Entry := ⟨253,2,1,false,false,0x103946c032b05861ad440d8a5ea812203aa208d4328902b194001⟩
private theorem c80 : decide r80.valid = true := by decide +kernel
private def r81 : Entry := ⟨253,2,1,false,true,0x855c6c0223c5862b1940d8a5e081234ac120880ea890297aa001⟩
private theorem c81 : decide r81.valid = true := by decide +kernel
private def r82 : Entry := ⟨253,2,1,true,false,0xe0e16c045e958634ac10d8ac65012350d62088c550901a80b001⟩
private theorem c82 : decide r82.valid = true := by decide +kernel
private def r83 : Entry := ⟨253,2,1,true,true,0x88f16c03832d8634af10d86b51012328f3208815709019433001⟩
private theorem c83 : decide r83.valid = true := by decide +kernel
private def r84 : Entry := ⟨254,1,0,false,false,0x11ce16c0d585186320540d87a828120350b20882e2890352ea001⟩
private theorem c84 : decide r84.valid = true := by decide +kernel
private def r85 : Entry := ⟨254,1,0,false,true,0x111316c03aa61863205c0d8d01a812352ea208d01a8901e941001⟩
private theorem c85 : decide r85.valid = true := by decide +kernel
private def r86 : Entry := ⟨254,1,0,true,false,0x1198d6c0d61598619c210d8b185012356142081942c902bc13001⟩
private theorem c86 : decide r86.valid = true := by decide +kernel
private def r87 : Entry := ⟨254,1,0,true,true,0x1199d6c03a5c586290b10d8d01701203c58208194cc902b2b3001⟩
private theorem c87 : decide r87.valid = true := by decide +kernel
private def r88 : Entry := ⟨255,0,1,false,false,0x111a16c055e05861ab010d87a0a8123522a208d1084903580a001⟩
private theorem c88 : decide r88.valid = true := by decide +kernel
private def r89 : Entry := ⟨255,0,1,false,true,0x3222a6c0d60c5861e4310d87ac041206b01208d10c4902b22a001⟩
private theorem c89 : decide r89.valid = true := by decide +kernel
private def r90 : Entry := ⟨255,0,1,true,false,0xe88b6c0d599586320e50d8b064c1206a532081a22c902b214001⟩
private theorem c90 : decide r90.valid = true := by decide +kernel
private def r91 : Entry := ⟨255,0,1,true,true,0x32a736c03a22d862988b0d8d11cc1203473208d11cc901e558001⟩
private theorem c91 : decide r91.valid = true := by decide +kernel
private def r92 : Entry := ⟨255,2,3,false,false,0xeae86c0795058608d540d8d6328121916a20822ba89010b21001⟩
private theorem c92 : decide r92.valid = true := by decide +kernel
private def r93 : Entry := ⟨255,2,3,false,true,0x23d706c0835c5860e5580d8645a812340c1208675089010b31001⟩
private theorem c93 : decide r93.valid = true := by decide +kernel
private def r94 : Entry := ⟨255,2,3,true,false,0x2c7816c067595861e5610d823550120e8d32083ab609006b0b001⟩
private theorem c94 : decide r94.valid = true := by decide +kernel
private def r95 : Entry := ⟨255,2,3,true,true,0x10af16c088e2d8620d710d85636012110f32088f5c09011d33001⟩
private theorem c95 : decide r95.valid = true := by decide +kernel

def entries3 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked :
    (entries3.all fun e => decide e.valid) = true := by
  simp only [entries3,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,Bool.true_and]

theorem valid3 (e : Entry) (h : e ∈ entries3) : e.valid :=
  of_decide_eq_true (List.all_eq_true.1 checked e h)

end Seven.GrownWord
