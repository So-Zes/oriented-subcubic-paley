module

public import Draft.Core.GrownWordWitness

@[expose] public section

/-!
# Enlarged-square witnesses for square words, group 1 of 4

The seven assignments in a row handle the long state and the six
possible source pairs of an alternating square.
-/

namespace Seven.GrownWord

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0,0,1,false,false,0x282e16c010b0586254c10d8953a8122acea208ab38490214ca001⟩
private theorem c0 : decide r0.valid = true := by decide +kernel
private def r1 : Entry := ⟨0,0,1,false,true,0x250b16c010bc586250b10d895304121c281208742c490214ea001⟩
private theorem c1 : decide r1.valid = true := by decide +kernel
private def r2 : Entry := ⟨0,0,1,true,false,0x2850b6c0868958614a250d82984c1214c132084e82c9014c54001⟩
private theorem c2 : decide r2.valid = true := by decide +kernel
private def r3 : Entry := ⟨0,0,1,true,true,0x43736c08582d8614a0b0d8298cc122a733208a9ccc9021a98001⟩
private theorem c3 : decide r3.valid = true := by decide +kernel
private def r4 : Entry := ⟨0,2,3,false,false,0x315286c04c105861d0540d872a281233aaa2084e1a89033961001⟩
private theorem c4 : decide r4.valid = true := by decide +kernel
private def r5 : Entry := ⟨0,2,3,false,true,0x1c2b06c0741c5862a8580d8ceaa8120d5012084e1089002971001⟩
private theorem c5 : decide r5.valid = true := by decide +kernel
private def r6 : Entry := ⟨0,2,3,true,false,0x138416c0b8195862a8610d886a50121ca93208aa160901828b001⟩
private theorem c6 : decide r6.valid = true := by decide +kernel
private def r7 : Entry := ⟨0,2,3,true,true,0xd5316c07412d861d0710d886a60121cab320870ac090182b3001⟩
private theorem c7 : decide r7.valid = true := by decide +kernel
private def r8 : Entry := ⟨1,0,1,false,false,0x25ca16c00a3058625ca10d8943a8122ad2a208772849021aca001⟩
private theorem c8 : decide r8.valid = true := by decide +kernel
private def r9 : Entry := ⟨1,0,1,false,true,0x250f16c085ac586250f10d897284122a8c12084c5c4900ad2a001⟩
private theorem c9 : decide r9.valid = true := by decide +kernel
private def r10 : Entry := ⟨1,0,1,true,false,0x2540b6c010e9586142250d82a04c122ad132084e04c9014d54001⟩
private theorem c10 : decide r10.valid = true := by decide +kernel
private def r11 : Entry := ⟨1,0,1,true,true,0x283336c08502d860d40b0d84c5cc12142332084c5cc9014a58001⟩
private theorem c11 : decide r11.valid = true := by decide +kernel
private def r12 : Entry := ⟨2,1,2,false,false,0x26aa16c09aa5186168680d85a1a8121d84a2085a1a89026aa1001⟩
private theorem c12 : decide r12.valid = true := by decide +kernel
private def r13 : Entry := ⟨2,1,2,false,true,0x287316c094a61860b5300d8842cc121686a208b9484901696a001⟩
private theorem c13 : decide r13.valid = true := by decide +kernel
private def r14 : Entry := ⟨2,1,2,true,false,0x210a56c09aa858626aa10d894a601213c542085014c9026a93001⟩
private theorem c14 : decide r14.valid = true := by decide +kernel
private def r15 : Entry := ⟨2,1,2,true,true,0x2a04b6c0a1cc5860b5310d82d4c0121d85820862acc90210b3001⟩
private theorem c15 : decide r15.valid = true := by decide +kernel
private def r16 : Entry := ⟨4,2,3,false,false,0x342a86c054105861e0540d8d2a4c1234aaa208d0aa89032961001⟩
private theorem c16 : decide r16.valid = true := by decide +kernel
private def r17 : Entry := ⟨4,2,3,false,true,0x1a8706c06a1c58634aa80d8d2aa81223a81208214cc90054f1001⟩
private theorem c17 : decide r17.valid = true := by decide +kernel
private def r18 : Entry := ⟨4,2,3,true,false,0x2b8616c038495862b0610d866a501234a93208a5460902c2cb001⟩
private theorem c18 : decide r18.valid = true := by decide +kernel
private def r19 : Entry := ⟨4,2,3,true,true,0x1a8716c05412d861a8710d8a546012085332086a1c090054f3001⟩
private theorem c19 : decide r19.valid = true := by decide +kernel
private def r20 : Entry := ⟨7,0,3,false,false,0x358a16c08830586358a10d8d5a841232b2a208163a890298ca001⟩
private theorem c20 : decide r20.valid = true := by decide +kernel
private def r21 : Entry := ⟨7,0,3,false,true,0x58f16c0662c586058f10d80d5c41222ac1208d6284903232a001⟩
private theorem c21 : decide r21.valid = true := by decide +kernel
private def r22 : Entry := ⟨7,0,3,true,false,0xc4256c030695861580b0d88d04c1232b132088884c9034554001⟩
private theorem c22 : decide r22.valid = true := by decide +kernel
private def r23 : Entry := ⟨7,0,3,true,true,0x1520b6c04602d8608b330d80d5cc120c4332080d5cc902c458001⟩
private theorem c23 : decide r23.valid = true := by decide +kernel
private def r24 : Entry := ⟨8,3,0,false,false,0x302d46c0aa65186189610d84ee8412314ca2089564c90215aa001⟩
private theorem c24 : decide r24.valid = true := by decide +kernel
private def r25 : Entry := ⟨8,3,0,false,true,0x255a86c02a561861ca310d8a98c4123162a208956a8901c361001⟩
private theorem c25 : decide r25.valid = true := by decide +kernel
private def r26 : Entry := ⟨8,3,0,true,false,0x183616c0aa6858604a8b0d809c4c12314d4208353509001513001⟩
private theorem c26 : decide r26.valid = true := by decide +kernel
private def r27 : Entry := ⟨8,3,0,true,true,0x142f16c0728c586250730d8a98cc12217582082a5609002873001⟩
private theorem c27 : decide r27.valid = true := by decide +kernel
private def r28 : Entry := ⟨11,3,2,false,false,0x264686c0ba251862e8a10d8991a8123344a208991a8902e8a1001⟩
private theorem c28 : decide r28.valid = true := by decide +kernel
private def r29 : Entry := ⟨11,3,2,false,true,0x133306c0362618618b310d85ac84122646a208062cc902656a001⟩
private theorem c29 : decide r29.valid = true := by decide +kernel
private def r30 : Entry := ⟨11,3,2,true,false,0x2e8a16c0ba28586018a50d81114c123345420836260902e893001⟩
private theorem c30 : decide r30.valid = true := by decide +kernel
private def r31 : Entry := ⟨11,3,2,true,true,0x133316c062cc58602a4b0d8a1acc12256582084ccc090018b3001⟩
private theorem c31 : decide r31.valid = true := by decide +kernel
private def r32 : Entry := ⟨13,2,1,false,false,0x66546c015105860cca80d8332a8122ccaa208b324c9022d61001⟩
private theorem c32 : decide r32.valid = true := by decide +kernel
private def r33 : Entry := ⟨13,2,1,false,true,0x2cca86c0899c586226700d840ccc122b881208b32a890150f1001⟩
private theorem c33 : decide r33.valid = true := by decide +kernel
private def r34 : Entry := ⟨13,2,1,true,false,0x3a616c018c958623a610d846c60122cc93208a5a50900cacb001⟩
private theorem c34 : decide r34.valid = true := by decide +kernel
private def r35 : Entry := ⟨13,2,1,true,true,0x226716c08112d86226710d8899c0121033320846c6090150f3001⟩
private theorem c35 : decide r35.valid = true := by decide +kernel
private def r36 : Entry := ⟨14,1,0,false,false,0x207616c08ae5186152d40d85664c1211cca208ad68490119aa001⟩
private theorem c36 : decide r36.valid = true := by decide +kernel
private def r37 : Entry := ⟨14,1,0,false,true,0x2c6316c088d6186159a80d8566a8122c62a2086a8c4900c761001⟩
private theorem c37 : decide r37.valid = true := by decide +kernel
private def r38 : Entry := ⟨14,1,0,true,false,0x2c08b6c0b168586087610d854b501211cd42086844c9011113001⟩
private theorem c38 : decide r38.valid = true := by decide +kernel
private def r39 : Entry := ⟨14,1,0,true,true,0x58736c0b18c5860c4f10d888d60121a3582086a8cc9022073001⟩
private theorem c39 : decide r39.valid = true := by decide +kernel
private def r40 : Entry := ⟨15,0,1,false,false,0x20d616c0a620586158c10d8886a812110ea208af284900c54b001⟩
private theorem c40 : decide r40.valid = true := by decide +kernel
private def r41 : Entry := ⟨15,0,1,false,true,0x2c6b16c0b1ac586086b10d8563041229881208685c490110ea001⟩
private theorem c41 : decide r41.valid = true := by decide +kernel
private def r42 : Entry := ⟨15,0,1,true,false,0x2c40b6c0a72958608ca50d88f54c1219813208ad02c90118d6001⟩
private theorem c42 : decide r42.valid = true := by decide +kernel
private def r43 : Entry := ⟨15,0,1,true,true,0x53336c0b102d8610b0b0d854ccc121a233208688cc9022a58001⟩
private theorem c43 : decide r43.valid = true := by decide +kernel
private def r44 : Entry := ⟨15,2,3,false,false,0x344686c08a905861eb140d8b1a28120346a2080d1a890358e1001⟩
private theorem c44 : decide r44.valid = true := by decide +kernel
private def r45 : Entry := ⟨15,2,3,false,true,0x1a3306c0162c58622a580d80d1a812234412088d10890058b1001⟩
private theorem c45 : decide r45.valid = true := by decide +kernel
private def r46 : Entry := ⟨15,2,3,true,false,0x234416c0ca9958632a610d8d59501234453208a626090158cb001⟩
private theorem c46 : decide r46.valid = true := by decide +kernel
private def r47 : Entry := ⟨15,2,3,true,true,0x34716c042c2d86058b10d88a960120567320868cc090058b3001⟩
private theorem c47 : decide r47.valid = true := by decide +kernel
private def r48 : Entry := ⟨18,3,2,false,false,0x264e86c00ae3586169610d8993a81202b8b208993a8902e521001⟩
private theorem c48 : decide r48.valid = true := by decide +kernel
private def r49 : Entry := ⟨18,3,2,false,true,0x133706c0366618618bb10d851d0412264ea208c6508900d99c001⟩
private theorem c49 : decide r49.valid = true := by decide +kernel
private def r50 : Entry := ⟨18,3,2,true,false,0x2a2c16c05a58586019650d81134c122e4d420894b60902e513001⟩
private theorem c50 : decide r50.valid = true := by decide +kernel
private def r51 : Entry := ⟨18,3,2,true,true,0x133716c062ec58602b8b0d82d6c212147582084cdc090019b3001⟩
private theorem c51 : decide r51.valid = true := by decide +kernel
private def r52 : Entry := ⟨20,0,1,false,false,0x2ccd46c0a540586085010d88b0a8121ac6a20857084901160a001⟩
private theorem c52 : decide r52.valid = true := by decide +kernel
private def r53 : Entry := ⟨20,0,1,false,true,0x2cc6a6c0898c5860ca0a0d88e8841229501208ac4c49022c2a001⟩
private theorem c53 : decide r53.valid = true := by decide +kernel
private def r54 : Entry := ⟨20,0,1,true,false,0x558b6c0b31958615c650d85714c121a8532086a14c9011614001⟩
private theorem c54 : decide r54.valid = true := by decide +kernel
private def r55 : Entry := ⟨20,0,1,true,true,0x202b36c0b314d860858b0d8541cc121ac65208ac1cc900cb98001⟩
private theorem c55 : decide r55.valid = true := by decide +kernel
private def r56 : Entry := ⟨20,2,3,false,false,0x343686c0ca5858619b940d88134c120676a20818ba89035521001⟩
private theorem c56 : decide r56.valid = true := by decide +kernel
private def r57 : Entry := ⟨20,2,3,false,true,0x195b06c00e5c586329680d819da81232761208153cc90055b1001⟩
private theorem c57 : decide r57.valid = true := by decide +kernel
private def r58 : Entry := ⟨20,2,3,true,false,0x329616c0ca59586329610d86565012204d3208b0b609035513001⟩
private theorem c58 : decide r58.valid = true := by decide +kernel
private def r59 : Entry := ⟨20,2,3,true,true,0x54f16c04252d86039710d8a536012054f3208656c09008533001⟩
private theorem c59 : decide r59.valid = true := by decide +kernel
private def r60 : Entry := ⟨27,1,2,false,false,0x265616c0a863586168e80d85a3a8122a18b2085a3a89016b21001⟩
private theorem c60 : decide r60.valid = true := by decide +kernel
private def r61 : Entry := ⟨27,1,2,false,true,0x287b16c094e61860b5700d88750812168ea20871504902539c001⟩
private theorem c61 : decide r61.valid = true := by decide +kernel
private def r62 : Entry := ⟨27,1,2,true,false,0x211656c099585860aac10d8363601216ad42085034c9016b13001⟩
private theorem c62 : decide r62.valid = true := by decide +kernel
private def r63 : Entry := ⟨27,1,2,true,true,0x2a18b6c0a1ec5860b5710d82d5c0121c558208c43cd10211b3001⟩
private theorem c63 : decide r63.valid = true := by decide +kernel
private def r64 : Entry := ⟨29,1,0,false,false,0x5d0a6c0b0851860cd540d857428121a80a2086a028902266a001⟩
private theorem c64 : decide r64.valid = true := by decide +kernel
private def r65 : Entry := ⟨29,1,0,false,true,0x205716c0b0e6186204580d8899a8121ad2a2086b4a89011ac1001⟩
private theorem c65 : decide r65.valid = true := by decide +kernel
private def r66 : Entry := ⟨29,1,0,true,false,0x5d0d6c0a5085860cae10d88e950122c2142086a02c900cc9d001⟩
private theorem c66 : decide r66.valid = true := by decide +kernel
private def r67 : Entry := ⟨29,1,0,true,true,0x2045d6c0a5ac586085710d88e970122c398208ae2cc9011b33001⟩
private theorem c67 : decide r67.valid = true := by decide +kernel
private def r68 : Entry := ⟨29,2,3,false,false,0x328e86c05430586350d40d8d2b4c1234aea2088154c9035421001⟩
private theorem c68 : decide r68.valid = true := by decide +kernel
private def r69 : Entry := ⟨29,2,3,false,true,0x195706c07852986328e80d8d2ba81222781208223cc901a831001⟩
private theorem c69 : decide r69.valid = true := by decide +kernel
private def r70 : Entry := ⟨29,2,3,true,false,0x328e16c03839586350e10d8655501234ad3208b0e60902c20b001⟩
private theorem c70 : decide r70.valid = true := by decide +kernel
private def r71 : Entry := ⟨29,2,3,true,true,0x2c38a6c05432d8634aea0d8a5e60120caf3208655c0900631d001⟩
private theorem c71 : decide r71.valid = true := by decide +kernel
private def r72 : Entry := ⟨36,0,3,false,false,0x34aa16c08b30586342a10d8d4284121a854208173a8902ccca001⟩
private theorem c72 : decide r72.valid = true := by decide +kernel
private def r73 : Entry := ⟨36,0,3,false,true,0x5cf16c0b0b2986054f10d8173c41222cc12088ea04903272a001⟩
private theorem c73 : decide r73.valid = true := by decide +kernel
private def r74 : Entry := ⟨36,0,3,true,false,0xca256c0330958615c0b0d85702c1222c132088984c901ac54001⟩
private theorem c74 : decide r74.valid = true := by decide +kernel
private def r75 : Entry := ⟨36,0,3,true,true,0x15c0b6c0a542d860cc330d80e5cc120cc332085702d102cc58001⟩
private theorem c75 : decide r75.valid = true := by decide +kernel
private def r76 : Entry := ⟨39,2,3,false,false,0x346a86c08f205861e4540d87a2281219894208d1aa890356a1001⟩
private theorem c76 : decide r76.valid = true := by decide +kernel
private def r77 : Entry := ⟨39,2,3,false,true,0x1aa706c0ad129862c4580d8234cc1223c812088f2089003d71001⟩
private theorem c77 : decide r77.valid = true := by decide +kernel
private def r78 : Entry := ⟨39,2,3,true,false,0x156416c0c8c95862b4610d8662501235893208b19609010d4b001⟩
private theorem c78 : decide r78.valid = true := by decide +kernel
private def r79 : Entry := ⟨39,2,3,true,true,0x1aa716c0b112d8623c818d8a74601208d332086a9c0902069d001⟩
private theorem c79 : decide r79.valid = true := by decide +kernel
private def r80 : Entry := ⟨40,0,1,false,false,0x2898a6c006a058614cc10d84e6a812142ea2084c428900acca001⟩
private theorem c80 : decide r80.valid = true := by decide +kernel
private def r81 : Entry := ⟨40,0,1,false,true,0x4ab16c006ac5860d4f10d82ea041214cc1208aa6a890142ea001⟩
private theorem c81 : decide r81.valid = true := by decide +kernel
private def r82 : Entry := ⟨40,0,1,true,false,0x2898d6c0a9895860d0a50d84c44c121ca13208ab02c9021b94001⟩
private theorem c82 : decide r82.valid = true := by decide +kernel
private def r83 : Entry := ⟨40,0,1,true,true,0x2829d6c0ab02d860d08d0d82a5cc121ca33208754cc902159c001⟩
private theorem c83 : decide r83.valid = true := by decide +kernel
private def r84 : Entry := ⟨40,3,2,false,false,0x167286c0b8a51862e2a10d8981a8123304a2081314c900ba94001⟩
private theorem c84 : decide r84.valid = true := by decide +kernel
private def r85 : Entry := ⟨40,3,2,false,true,0xbab06c09716186282b10d8b8284122606a20806acc902676a001⟩
private theorem c85 : decide r85.valid = true := by decide +kernel
private def r86 : Entry := ⟨40,3,2,true,false,0x167216c0b8a8586015250d89814c1233054208971609004a93001⟩
private theorem c86 : decide r86.valid = true := by decide +kernel
private def r87 : Entry := ⟨40,3,2,true,true,0x25c4a6c0a0ac58602c4b0d85849412250582082eac09001ab3001⟩
private theorem c87 : decide r87.valid = true := by decide +kernel
private def r88 : Entry := ⟨43,1,0,false,false,0x287946c08465186140d40d82832812140ca208a868490211aa001⟩
private theorem c88 : decide r88.valid = true := by decide +kernel
private def r89 : Entry := ⟨43,1,0,false,true,0x253aa6c00ac61860d6a80d84cea8122a22a208760c49021161001⟩
private theorem c89 : decide r89.valid = true := by decide +kernel
private def r90 : Entry := ⟨43,1,0,true,false,0x28c8b6c08458586141a10d82835012140d42084cc4c900aad6001⟩
private theorem c90 : decide r90.valid = true := by decide +kernel
private def r91 : Entry := ⟨43,1,0,true,true,0x44736c0a88a986140f10d84f46012147a8208a88cc90147a5001⟩
private theorem c91 : decide r91.valid = true := by decide +kernel
private def r92 : Entry := ⟨43,3,2,false,false,0x26a686c0cd151861d3210d8634a8122e893208c19a89016ae1001⟩
private theorem c92 : decide r92.valid = true := by decide +kernel
private def r93 : Entry := ⟨43,3,2,false,true,0xbcb06c0991a18628cb10d8ba2841218d2a208a1acc90286b1001⟩
private theorem c93 : decide r93.valid = true := by decide +kernel
private def r94 : Entry := ⟨43,3,2,true,false,0x16b216c074c858601ca50d8ba24c122e894208959609004693001⟩
private theorem c94 : decide r94.valid = true := by decide +kernel
private def r95 : Entry := ⟨43,3,2,true,true,0x286b16c0a32c5860230b0d8062cc120d8982082f2c090286b3001⟩
private theorem c95 : decide r95.valid = true := by decide +kernel

def entries0 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked :
    (entries0.all fun e => decide e.valid) = true := by
  simp only [entries0,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,Bool.true_and]

theorem valid0 (e : Entry) (h : e ∈ entries0) : e.valid :=
  of_decide_eq_true (List.all_eq_true.1 checked e h)

end Seven.GrownWord
