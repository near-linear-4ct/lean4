import TenBalance
import TenNet8_1280
import NineAskedPack8_40
import TenNet8_1281
import TenNet8_1282
import TenNet8_1283
import TenNet8_1284
import TenNet8_1285
import TenNet8_1286
import TenNet8_1287
import TenNet8_1288
import TenNet8_1289
import TenNet8_1290
import TenNet8_1291
import TenNet8_1292
import TenNet8_1293
import TenNet8_1294
import TenNet8_1295
import TenNet8_1296
import TenNet8_1297
import TenNet8_1298
import TenNet8_1299
import TenNet8_1300
import TenNet8_1301
import TenNet8_1302
import TenNet8_1303
import TenNet8_1304
import TenNet8_1305
import TenNet8_1306
import TenNet8_1307
import TenNet8_1308
import TenNet8_1309
import TenNet8_1310
import TenNet8_1311

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_40 : List (List (List Nat)) := [pack8_1280,pack8_1281,pack8_1282,pack8_1283,pack8_1284,pack8_1285,pack8_1286,pack8_1287,pack8_1288,pack8_1289,pack8_1290,pack8_1291,pack8_1292,pack8_1293,pack8_1294,pack8_1295,pack8_1296,pack8_1297,pack8_1298,pack8_1299,pack8_1300,pack8_1301,pack8_1302,pack8_1303,pack8_1304,pack8_1305,pack8_1306,pack8_1307,pack8_1308,pack8_1309,pack8_1310,pack8_1311]

theorem net8_40 : ∀ w ∈ cluster8_40.flatten, Impossible w :=
    (netCons (netChecked asked8_1280 verified8_1280)
    (netCons (netChecked asked8_1281 verified8_1281)
    (netCons (netChecked asked8_1282 verified8_1282)
    (netCons (netChecked asked8_1283 verified8_1283)
    (netCons (netChecked asked8_1284 verified8_1284)
    (netCons (netChecked asked8_1285 verified8_1285)
    (netCons (netChecked asked8_1286 verified8_1286)
    (netCons (netChecked asked8_1287 verified8_1287)
    (netCons (netChecked asked8_1288 verified8_1288)
    (netCons (netChecked asked8_1289 verified8_1289)
    (netCons (netChecked asked8_1290 verified8_1290)
    (netCons (netChecked asked8_1291 verified8_1291)
    (netCons (netChecked asked8_1292 verified8_1292)
    (netCons (netChecked asked8_1293 verified8_1293)
    (netCons (netChecked asked8_1294 verified8_1294)
    (netCons (netChecked asked8_1295 verified8_1295)
    (netCons (netChecked asked8_1296 verified8_1296)
    (netCons (netChecked asked8_1297 verified8_1297)
    (netCons (netChecked asked8_1298 verified8_1298)
    (netCons (netChecked asked8_1299 verified8_1299)
    (netCons (netChecked asked8_1300 verified8_1300)
    (netCons (netChecked asked8_1301 verified8_1301)
    (netCons (netChecked asked8_1302 verified8_1302)
    (netCons (netChecked asked8_1303 verified8_1303)
    (netCons (netChecked asked8_1304 verified8_1304)
    (netCons (netChecked asked8_1305 verified8_1305)
    (netCons (netChecked asked8_1306 verified8_1306)
    (netCons (netChecked asked8_1307 verified8_1307)
    (netCons (netChecked asked8_1308 verified8_1308)
    (netCons (netChecked asked8_1309 verified8_1309)
    (netCons (netChecked asked8_1310 verified8_1310)
    (netCons (netChecked asked8_1311 verified8_1311)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree
