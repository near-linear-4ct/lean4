import TenBalance
import TenNet8_416
import NineAskedPack8_13
import TenNet8_417
import TenNet8_418
import TenNet8_419
import TenNet8_420
import TenNet8_421
import TenNet8_422
import TenNet8_423
import TenNet8_424
import TenNet8_425
import TenNet8_426
import TenNet8_427
import TenNet8_428
import TenNet8_429
import TenNet8_430
import TenNet8_431
import TenNet8_432
import TenNet8_433
import TenNet8_434
import TenNet8_435
import TenNet8_436
import TenNet8_437
import TenNet8_438
import TenNet8_439
import TenNet8_440
import TenNet8_441
import TenNet8_442
import TenNet8_443
import TenNet8_444
import TenNet8_445
import TenNet8_446
import TenNet8_447

namespace DFlat.Cartwheel.Tree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def cluster8_13 : List (List (List Nat)) := [pack8_416,pack8_417,pack8_418,pack8_419,pack8_420,pack8_421,pack8_422,pack8_423,pack8_424,pack8_425,pack8_426,pack8_427,pack8_428,pack8_429,pack8_430,pack8_431,pack8_432,pack8_433,pack8_434,pack8_435,pack8_436,pack8_437,pack8_438,pack8_439,pack8_440,pack8_441,pack8_442,pack8_443,pack8_444,pack8_445,pack8_446,pack8_447]

theorem net8_13 : ∀ w ∈ cluster8_13.flatten, Impossible w :=
    (netCons (netChecked asked8_416 verified8_416)
    (netCons (netChecked asked8_417 verified8_417)
    (netCons (netChecked asked8_418 verified8_418)
    (netCons (netChecked asked8_419 verified8_419)
    (netCons (netChecked asked8_420 verified8_420)
    (netCons (netChecked asked8_421 verified8_421)
    (netCons (netChecked asked8_422 verified8_422)
    (netCons (netChecked asked8_423 verified8_423)
    (netCons (netChecked asked8_424 verified8_424)
    (netCons (netChecked asked8_425 verified8_425)
    (netCons (netChecked asked8_426 verified8_426)
    (netCons (netChecked asked8_427 verified8_427)
    (netCons (netChecked asked8_428 verified8_428)
    (netCons (netChecked asked8_429 verified8_429)
    (netCons (netChecked asked8_430 verified8_430)
    (netCons (netChecked asked8_431 verified8_431)
    (netCons (netChecked asked8_432 verified8_432)
    (netCons (netChecked asked8_433 verified8_433)
    (netCons (netChecked asked8_434 verified8_434)
    (netCons (netChecked asked8_435 verified8_435)
    (netCons (netChecked asked8_436 verified8_436)
    (netCons (netChecked asked8_437 verified8_437)
    (netCons (netChecked asked8_438 verified8_438)
    (netCons (netChecked asked8_439 verified8_439)
    (netCons (netChecked asked8_440 verified8_440)
    (netCons (netChecked asked8_441 verified8_441)
    (netCons (netChecked asked8_442 verified8_442)
    (netCons (netChecked asked8_443 verified8_443)
    (netCons (netChecked asked8_444 verified8_444)
    (netCons (netChecked asked8_445 verified8_445)
    (netCons (netChecked asked8_446 verified8_446)
    (netCons (netChecked asked8_447 verified8_447)
    netNil))))))))))))))))))))))))))))))))
end DFlat.Cartwheel.Tree
