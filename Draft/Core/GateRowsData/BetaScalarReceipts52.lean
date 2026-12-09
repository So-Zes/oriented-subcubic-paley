module

public import Draft.Core.GateRowsData.ScalarOrbit3x3016Join
public import Draft.Core.GateRowsData.BetaIrreducible1Book
public import Draft.Core.GateRowsData.BetaIrreducible1Expanded
public import Draft.Core.GateRowsData.BetaIrreducible22Book
public import Draft.Core.GateRowsData.BetaIrreducible22Expanded
public import Draft.Core.GateRowsData.BetaIrreducible29Book
public import Draft.Core.GateRowsData.BetaIrreducible29Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts52

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2808_addresses : Array Nat := (wordBlock 10 60 0x17c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244809c260942408c220842007c1e0741c06c1a0541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x4150440d02405003fcb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c6218460 ++
      wordBlock 10 60 0x5dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c4d9354d1334c9314c12f4b92d46d1a4651845d164551444d124451043d0e4350c42d0a4250841d06 ++
      wordBlock 10 60 0x74dd2745d073dce735cc72dca725c871dc6715c470dc2705c067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e578 ++
      wordBlock 10 60 0x1285f178571585a16c591604f1385314850144471183d0f03b0e84511043108411003f0f8190601605c0f038080240100003008100440c0340b028050100601ddc76dda765d875dd6755d4 ++
      wordBlock 10 60 0x3f8fd3e8f93c4f03a4e83dcf63e0f53d0f23ccef3b8ed3b0eb3a897258952508922083208812007f1f8992609b2689224c9123c902388b2288d23087218852105d17055150491204d1304b ++
      wordBlock 10 60 0x5d1765dd6c5b56e5bd61581635895d5715f579675996559159561575595b5695354954555294a92b4a127499254912c481214751c47d1e4892341103419053fd024050041d0a425083f0fb ++
      wordBlock 10 60 0x86e1c886228821f88e2487a1d869b76e1b66d5b36d1b26c5b06b9af6b1ad6fdbe6f5bc6edba6e5a96a1a268dab6a9a669da5691a06857a5ed785e5735c9705c56b5a9685a57e5fd7d5f175 ++
      wordBlock 10 60 0x1645815c5616c5a0cc320bc2e0c4300b42c0e4380dc360d4340a4280ac2a020090441001807014040380f0000100c0202c0a0340c8ce328c2348c62a8b62c8ae2689e258da358be2e8a229 ++
      wordBlock 10 60 0x354d7350d3344d2394e4384e038ce2318c5310c3340cf300bf308c12f8bd338cd330cb2e0b72ecba2f0b92d0b32d8b5328c9320c71545417c5e1405113c4e14c521745c12c4a120491344c ++
      wordBlock 10 60 0x5755c5956459d665856058d625354c5455053d4e521495294b4fd40505475194551143509384dd3c4ed3e4f5394e901400ff4090841d0a4250541103418db368de37cdd370e7398d9360d6 ++
      wordBlock 10 60 0x7f5ff7c1ef7c9f17b9ed7e9fb7f1ec7adea7a5f67d5f47cdf87e5f7785e2781df79de8795e6791e3779dd5c9735c5705f97f5f17d5b16d5bd6e5ed7a5e1795a1695a96b5dd765d17557d5e ++
      wordBlock 10 27 0x2118420e8360f85e19862168320b82a15852088261284e0781a0180e0080a04815fe).toArray

theorem row2808_length : List.length BetaIrreducible1Expanded.m2808.bad = 747 := by decide +kernel

theorem row2808_window0 : Scalars.locatedWindow BetaIrreducible1Expanded.m2808.bad beta1betaModes.m2808.bad row2808_addresses 0 100 = true := by decide +kernel

theorem row2808_window1 : Scalars.locatedWindow BetaIrreducible1Expanded.m2808.bad beta1betaModes.m2808.bad row2808_addresses 100 100 = true := by decide +kernel

theorem row2808_window2 : Scalars.locatedWindow BetaIrreducible1Expanded.m2808.bad beta1betaModes.m2808.bad row2808_addresses 200 87 = true := by decide +kernel

theorem row2808_window3 : Scalars.locatedWindow BetaIrreducible1Expanded.m2808.bad beta1betaModes.m2808.bad row2808_addresses 287 70 = true := by decide +kernel

theorem row2808_window4 : Scalars.locatedWindow BetaIrreducible1Expanded.m2808.bad beta1betaModes.m2808.bad row2808_addresses 357 59 = true := by decide +kernel

theorem row2808_window5 : Scalars.locatedWindow BetaIrreducible1Expanded.m2808.bad beta1betaModes.m2808.bad row2808_addresses 416 53 = true := by decide +kernel

theorem row2808_window6 : Scalars.locatedWindow BetaIrreducible1Expanded.m2808.bad beta1betaModes.m2808.bad row2808_addresses 469 48 = true := by decide +kernel

theorem row2808_window7 : Scalars.locatedWindow BetaIrreducible1Expanded.m2808.bad beta1betaModes.m2808.bad row2808_addresses 517 44 = true := by decide +kernel

theorem row2808_window8 : Scalars.locatedWindow BetaIrreducible1Expanded.m2808.bad beta1betaModes.m2808.bad row2808_addresses 561 41 = true := by decide +kernel

theorem row2808_window9 : Scalars.locatedWindow BetaIrreducible1Expanded.m2808.bad beta1betaModes.m2808.bad row2808_addresses 602 39 = true := by decide +kernel

theorem row2808_window10 : Scalars.locatedWindow BetaIrreducible1Expanded.m2808.bad beta1betaModes.m2808.bad row2808_addresses 641 36 = true := by decide +kernel

theorem row2808_window11 : Scalars.locatedWindow BetaIrreducible1Expanded.m2808.bad beta1betaModes.m2808.bad row2808_addresses 677 35 = true := by decide +kernel

theorem row2808_window12 : Scalars.locatedWindow BetaIrreducible1Expanded.m2808.bad beta1betaModes.m2808.bad row2808_addresses 712 33 = true := by decide +kernel

theorem row2808_window13 : Scalars.locatedWindow BetaIrreducible1Expanded.m2808.bad beta1betaModes.m2808.bad row2808_addresses 745 2 = true := by decide +kernel

theorem row2808 : Scalars.Receipt GateBits.models[3]! 2808 beta1betaModes.m2808.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible1Modes.m2808) (expanded := BetaIrreducible1Expanded.m2808.bad)
    (ids := BetaPrefixes.p33) (addresses := row2808_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible1Book.complete2808
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2808_window0 row2808_window1) row2808_window2) row2808_window3) row2808_window4) row2808_window5) row2808_window6) row2808_window7) row2808_window8) row2808_window9) row2808_window10) row2808_window11) row2808_window12) row2808_window13); rw [row2808_length]; exact h))

def row3004_addresses : Array Nat := (wordBlock 9 60 0x361acd4693419ccc653218c6a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281206028100600 ++
      wordBlock 9 60 0x88c421f0e86c32170a84c220f0682c12070280c01fefe7ebf1f6fa7cbe1eef67abd1e6f278bc1deee76bb1d6ea6db69b2d86bb59aad23c1dcec753a1cce471381bcdc6d ++
      wordBlock 9 60 0x1f0fc763c1c0d80e040181403e6f2f93c7e2f0f83bbd8ebf1b8bc4e1f0b83bcddeeb735bad566b157ab556a953a9546a14fa7536994ba55269147a351689168ac522712 ++
      wordBlock 9 60 0x6733598ca65b258ec8683458cc56230d84c1602f97ebd5e180ba5e2d16cc25f2e160b24a24988ac552b93ca04d2714ca8512913096481d0e46e462010c84411e91c8845 ++
      wordBlock 9 60 0xd369749a3d168673389bcce83429f4f2873fa04f6753b9acda6931994c25d2d964ae5f2894c8e4d25924863d1d93c8a411f8e46e312a8d4662ee5723a5d0e77338da8cf ++
      wordBlock 9 60 0x3da29048843a19128142a00fe84419f8fa7a3c82006050200be9f2f9fc7e1eff777fb5d9eaf53add3e974781bfdf6f75bb8d96cf61b1db6df69b5d7ebb59abd56a751a7 ++
      wordBlock 9 60 0xb0571c2e26fb81bcdc6eb4d68b85dae96eb959ac564b65aac15cad562ad5ea9552a14ea64f285449c4ea81369f4ca694aa451a5d309647a411c8d4a255269248a31167c ++
      wordBlock 9 60 0xcde673197c967b399dc8e431f8cc5e3b1b8ac4deaf388bc6130787c161b0380c2dfefd7bbe5f6ed77badd2e772b8dc2bd5fb4da2d76ab7d9acf6eb2db2db63b2576c561 ++
      wordBlock 9 27 0x7b7d7eaf67a7d1e7ef773b7d0e773f9bcce5f2795c8e3e833f95cb653279a).toArray

theorem row3004_length : List.length BetaIrreducible29Expanded.m3004.bad = 507 := by decide +kernel

theorem row3004_window0 : Scalars.locatedWindow BetaIrreducible29Expanded.m3004.bad beta1betaModes.m3004.bad row3004_addresses 0 100 = true := by decide +kernel

theorem row3004_window1 : Scalars.locatedWindow BetaIrreducible29Expanded.m3004.bad beta1betaModes.m3004.bad row3004_addresses 100 100 = true := by decide +kernel

theorem row3004_window2 : Scalars.locatedWindow BetaIrreducible29Expanded.m3004.bad beta1betaModes.m3004.bad row3004_addresses 200 87 = true := by decide +kernel

theorem row3004_window3 : Scalars.locatedWindow BetaIrreducible29Expanded.m3004.bad beta1betaModes.m3004.bad row3004_addresses 287 70 = true := by decide +kernel

theorem row3004_window4 : Scalars.locatedWindow BetaIrreducible29Expanded.m3004.bad beta1betaModes.m3004.bad row3004_addresses 357 59 = true := by decide +kernel

theorem row3004_window5 : Scalars.locatedWindow BetaIrreducible29Expanded.m3004.bad beta1betaModes.m3004.bad row3004_addresses 416 53 = true := by decide +kernel

theorem row3004_window6 : Scalars.locatedWindow BetaIrreducible29Expanded.m3004.bad beta1betaModes.m3004.bad row3004_addresses 469 38 = true := by decide +kernel

theorem row3004 : Scalars.Receipt GateBits.models[3]! 3004 beta1betaModes.m3004.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible29Modes.m3004) (expanded := BetaIrreducible29Expanded.m3004.bad)
    (ids := BetaPrefixes.p331) (addresses := row3004_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible29Book.complete3004
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3004_window0 row3004_window1) row3004_window2) row3004_window3) row3004_window4) row3004_window5) row3004_window6); rw [row3004_length]; exact h))

theorem row3016 : Scalars.Receipt GateBits.models[3]! 3016 beta1betaModes.m3016.bad :=
  ScalarOrbit3x3016.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible22Book.complete3016

end Seven.GateSheet.BetaScalarReceipts52
