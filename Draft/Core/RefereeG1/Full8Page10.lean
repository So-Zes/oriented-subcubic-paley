module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_50
public import Draft.Parts.Tables.GateG1_51

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page10

open GateSheet GateBits

def codes : List Nat := [13321, 13537, 14023, 15481, 13555, 14041, 15499, 14257, 15715, 16201, 2028, 2035, 4213, 8587, 4942, 4951, 4969, 5671, 11503, 13717, 14419, 15877, 5941, 6157, 14689, 14905, 17605, 17821, 209, 452, 938, 2396, 6770, 221, 227, 2405, 6779, 230, 464, 950, 2408, 6782, 470, 956]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 13321) P1253 W1253 B1253
      (by decide +kernel) (by decide +kernel) rfl T1253,
    PublishedFull.of_table (stencil models[8]! 13537) P1254 W1254 B1254
      (by decide +kernel) (by decide +kernel) rfl T1254,
    PublishedFull.of_table (stencil models[8]! 14023) P1255 W1255 B1255
      (by decide +kernel) (by decide +kernel) rfl T1255,
    PublishedFull.of_table (stencil models[8]! 15481) P1256 W1256 B1256
      (by decide +kernel) (by decide +kernel) rfl T1256,
    PublishedFull.of_table (stencil models[8]! 13555) P1257 W1257 B1257
      (by decide +kernel) (by decide +kernel) rfl T1257,
    PublishedFull.of_table (stencil models[8]! 14041) P1258 W1258 B1258
      (by decide +kernel) (by decide +kernel) rfl T1258,
    PublishedFull.of_table (stencil models[8]! 15499) P1259 W1259 B1259
      (by decide +kernel) (by decide +kernel) rfl T1259,
    PublishedFull.of_table (stencil models[8]! 14257) P1260 W1260 B1260
      (by decide +kernel) (by decide +kernel) rfl T1260,
    PublishedFull.of_table (stencil models[8]! 15715) P1261 W1261 B1261
      (by decide +kernel) (by decide +kernel) rfl T1261,
    PublishedFull.of_table (stencil models[8]! 16201) P1262 W1262 B1262
      (by decide +kernel) (by decide +kernel) rfl T1262,
    PublishedFull.of_table (stencil models[8]! 2028) P1263 W1263 B1263
      (by decide +kernel) (by decide +kernel) rfl T1263,
    PublishedFull.of_table (stencil models[8]! 2035) P1264 W1264 B1264
      (by decide +kernel) (by decide +kernel) rfl T1264,
    PublishedFull.of_table (stencil models[8]! 4213) P1265 W1265 B1265
      (by decide +kernel) (by decide +kernel) rfl T1265,
    PublishedFull.of_table (stencil models[8]! 8587) P1266 W1266 B1266
      (by decide +kernel) (by decide +kernel) rfl T1266,
    PublishedFull.of_table (stencil models[8]! 4942) P1267 W1267 B1267
      (by decide +kernel) (by decide +kernel) rfl T1267,
    PublishedFull.of_table (stencil models[8]! 4951) P1268 W1268 B1268
      (by decide +kernel) (by decide +kernel) rfl T1268,
    PublishedFull.of_table (stencil models[8]! 4969) P1269 W1269 B1269
      (by decide +kernel) (by decide +kernel) rfl T1269,
    PublishedFull.of_table (stencil models[8]! 5671) P1270 W1270 B1270
      (by decide +kernel) (by decide +kernel) rfl T1270,
    PublishedFull.of_table (stencil models[8]! 11503) P1271 W1271 B1271
      (by decide +kernel) (by decide +kernel) rfl T1271,
    PublishedFull.of_table (stencil models[8]! 13717) P1272 W1272 B1272
      (by decide +kernel) (by decide +kernel) rfl T1272,
    PublishedFull.of_table (stencil models[8]! 14419) P1273 W1273 B1273
      (by decide +kernel) (by decide +kernel) rfl T1273,
    PublishedFull.of_table (stencil models[8]! 15877) P1274 W1274 B1274
      (by decide +kernel) (by decide +kernel) rfl T1274,
    PublishedFull.of_table (stencil models[8]! 5941) P1275 W1275 B1275
      (by decide +kernel) (by decide +kernel) rfl T1275,
    PublishedFull.of_table (stencil models[8]! 6157) P1276 W1276 B1276
      (by decide +kernel) (by decide +kernel) rfl T1276,
    PublishedFull.of_table (stencil models[8]! 14689) P1277 W1277 B1277
      (by decide +kernel) (by decide +kernel) rfl T1277,
    PublishedFull.of_table (stencil models[8]! 14905) P1278 W1278 B1278
      (by decide +kernel) (by decide +kernel) rfl T1278,
    PublishedFull.of_table (stencil models[8]! 17605) P1279 W1279 B1279
      (by decide +kernel) (by decide +kernel) rfl T1279,
    PublishedFull.of_table (stencil models[8]! 17821) P1280 W1280 B1280
      (by decide +kernel) (by decide +kernel) rfl T1280,
    PublishedFull.of_table (stencil models[8]! 209) P1281 W1281 B1281
      (by decide +kernel) (by decide +kernel) rfl T1281,
    PublishedFull.of_table (stencil models[8]! 452) P1282 W1282 B1282
      (by decide +kernel) (by decide +kernel) rfl T1282,
    PublishedFull.of_table (stencil models[8]! 938) P1283 W1283 B1283
      (by decide +kernel) (by decide +kernel) rfl T1283,
    PublishedFull.of_table (stencil models[8]! 2396) P1284 W1284 B1284
      (by decide +kernel) (by decide +kernel) rfl T1284,
    PublishedFull.of_table (stencil models[8]! 6770) P1285 W1285 B1285
      (by decide +kernel) (by decide +kernel) rfl T1285,
    PublishedFull.of_table (stencil models[8]! 221) P1286 W1286 B1286
      (by decide +kernel) (by decide +kernel) rfl T1286,
    PublishedFull.of_table (stencil models[8]! 227) P1287 W1287 B1287
      (by decide +kernel) (by decide +kernel) rfl T1287,
    PublishedFull.of_table (stencil models[8]! 2405) P1288 W1288 B1288
      (by decide +kernel) (by decide +kernel) rfl T1288,
    PublishedFull.of_table (stencil models[8]! 6779) P1289 W1289 B1289
      (by decide +kernel) (by decide +kernel) rfl T1289,
    PublishedFull.of_table (stencil models[8]! 230) P1290 W1290 B1290
      (by decide +kernel) (by decide +kernel) rfl T1290,
    PublishedFull.of_table (stencil models[8]! 464) P1291 W1291 B1291
      (by decide +kernel) (by decide +kernel) rfl T1291,
    PublishedFull.of_table (stencil models[8]! 950) P1292 W1292 B1292
      (by decide +kernel) (by decide +kernel) rfl T1292,
    PublishedFull.of_table (stencil models[8]! 2408) P1293 W1293 B1293
      (by decide +kernel) (by decide +kernel) rfl T1293,
    PublishedFull.of_table (stencil models[8]! 6782) P1294 W1294 B1294
      (by decide +kernel) (by decide +kernel) rfl T1294,
    PublishedFull.of_table (stencil models[8]! 470) P1295 W1295 B1295
      (by decide +kernel) (by decide +kernel) rfl T1295,
    PublishedFull.of_table (stencil models[8]! 956) P1296 W1296 B1296
      (by decide +kernel) (by decide +kernel) rfl T1296,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page10
