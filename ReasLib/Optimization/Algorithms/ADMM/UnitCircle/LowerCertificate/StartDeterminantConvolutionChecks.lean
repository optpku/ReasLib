module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantConvolution
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentLookup

namespace ADMM.UnitCircle.LowerCertificate.Determinant

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 0 through 7. -/
public theorem startDeterminantCoefficientCheck0To7 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (0 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (0 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 8 through 15. -/
public theorem startDeterminantCoefficientCheck8To15 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (8 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (8 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 16 through 23. -/
public theorem startDeterminantCoefficientCheck16To23 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (16 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (16 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 24 through 31. -/
public theorem startDeterminantCoefficientCheck24To31 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (24 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (24 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 32 through 39. -/
public theorem startDeterminantCoefficientCheck32To39 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (32 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (32 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 40 through 47. -/
public theorem startDeterminantCoefficientCheck40To47 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (40 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (40 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 48 through 55. -/
public theorem startDeterminantCoefficientCheck48To55 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (48 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (48 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 56 through 63. -/
public theorem startDeterminantCoefficientCheck56To63 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (56 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (56 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 64 through 71. -/
public theorem startDeterminantCoefficientCheck64To71 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (64 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (64 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the exact direct determinant convolution at indices 72 through 79. -/
public theorem startDeterminantCoefficientCheck72To79 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (72 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (72 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 80 through 87 agree with the direct convolution of the fixed diagonal,
start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck80To87 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (80 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (80 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 88 through 95. -/
public theorem startDeterminantCoefficientCheck88To95 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (88 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (88 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored start-endpoint integer Laurent numerators
agree with the exact direct determinant convolution at indices 96 through 103. -/
public theorem startDeterminantCoefficientCheck96To103 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (96 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (96 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 104 through 111. -/
public theorem startDeterminantCoefficientCheck104To111 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (104 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (104 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 112 through 119. -/
public theorem startDeterminantCoefficientCheck112To119 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (112 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (112 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 120 through 127. -/
public theorem startDeterminantCoefficientCheck120To127 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (120 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (120 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 128 through 135. -/
public theorem startDeterminantCoefficientCheck128To135 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (128 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (128 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the exact stored integer Laurent numerators of the starting-endpoint
determinant agree with the direct determinant convolution at indices 136 through 143. -/
public theorem startDeterminantCoefficientCheck136To143 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (136 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (136 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 144 through 151. -/
public theorem startDeterminantCoefficientCheck144To151 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (144 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (144 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the starting determinant
agree with the direct determinant convolution at indices 152 through 159. -/
public theorem startDeterminantCoefficientCheck152To159 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (152 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (152 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 160 through 167. -/
public theorem startDeterminantCoefficientCheck160To167 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (160 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (160 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 168 through 175. -/
public theorem startDeterminantCoefficientCheck168To175 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (168 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (168 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the exact direct determinant convolution at indices 176 through 183. -/
public theorem startDeterminantCoefficientCheck176To183 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (176 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (176 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 184 through 191. -/
public theorem startDeterminantCoefficientCheck184To191 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (184 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (184 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 192 through 199. -/
public theorem startDeterminantCoefficientCheck192To199 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (192 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (192 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 200 through 207. -/
public theorem startDeterminantCoefficientCheck200To207 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (200 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (200 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 208 through 215. -/
public theorem startDeterminantCoefficientCheck208To215 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (208 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (208 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 216 through 223. -/
public theorem startDeterminantCoefficientCheck216To223 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (216 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (216 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the start-endpoint determinant agree with the
direct determinant convolution at coefficient indices 224 through 231. -/
public theorem startDeterminantCoefficientCheck224To231 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (224 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (224 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the start-endpoint determinant agree with the
direct shifted determinant convolution at indices 232 through 239. -/
public theorem startDeterminantCoefficientCheck232To239 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (232 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (232 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start determinant
agree with the direct determinant convolution at indices 240 through 247. -/
public theorem startDeterminantCoefficientCheck240To247 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (240 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (240 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 256 through 263. -/
public theorem startDeterminantCoefficientCheck256To263 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (256 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (256 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 264 through 271. -/
public theorem startDeterminantCoefficientCheck264To271 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (264 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (264 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct convolution of the fixed coefficient lookups at indices
272 through 279. -/
public theorem startDeterminantCoefficientCheck272To279 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (272 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (272 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 280 through 287. -/
public theorem startDeterminantCoefficientCheck280To287 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (280 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (280 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree exactly with the direct determinant convolution at indices 288 through 295. -/
public theorem startDeterminantCoefficientCheck288To295 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (288 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (288 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 296 through 303. -/
public theorem startDeterminantCoefficientCheck296To303 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (296 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (296 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored start-endpoint determinant numerators at indices
304 through 311 agree with the direct integer convolution of the fixed diagonal, start
second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck304To311 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (304 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (304 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 320 through 327. -/
public theorem startDeterminantCoefficientCheck320To327 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (320 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (320 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 328 through 335. -/
public theorem startDeterminantCoefficientCheck328To335 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (328 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (328 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 336 through 343. -/
public theorem startDeterminantCoefficientCheck336To343 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (336 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (336 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored start-endpoint integer Laurent numerators at indices
312 through 319 agree with the direct shifted determinant convolution of the diagonal, start second,
and start cross coefficient lookups. -/
public theorem startCheck039 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (312 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (312 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 344 through 351. -/
public theorem startDeterminantCoefficientCheck344To351 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (344 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (344 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the start-endpoint determinant agree with the
direct determinant convolution at indices 352 through 359. -/
public theorem startDeterminantCoefficientCheck352To359 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (352 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (352 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 360 through 367 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck360To367 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (360 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (360 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct shifted determinant convolution at indices 384 through 391. -/
public theorem startDeterminantCoefficientCheck384To391 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (384 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (384 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel computation checks that the stored integer Laurent numerators of the
start-endpoint determinant agree with the direct determinant convolution at indices 392 through
399. -/
public theorem startDeterminantCoefficientCheck392To399 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (392 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (392 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 408 through 415. -/
public theorem startDeterminantCoefficientCheck408To415 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (408 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (408 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 400 through 407 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck400To407 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (400 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (400 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 416 through 423 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck416To423 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (416 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (416 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored start-endpoint integer Laurent numerators agree
with the direct determinant convolution at indices 424 through 431. -/
public theorem startDeterminantCoefficientCheck424To431 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (424 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (424 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 432 through 439. -/
public theorem startDeterminantCoefficientCheck432To439 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (432 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (432 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the start-endpoint determinant agree with the
direct determinant convolution at indices 440 through 447. -/
public theorem startDeterminantCoefficientCheck440To447 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (440 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (440 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the start-endpoint determinant agree with the
direct shifted determinant convolution at indices 448 through 455. -/
public theorem startDeterminantCoefficientCheck448To455 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (448 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (448 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 464 through 471. -/
public theorem startDeterminantCoefficientCheck464To471 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (464 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (464 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 472 through 479. -/
public theorem startDeterminantCoefficientCheck472To479 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (472 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (472 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 480 through 487 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck480To487 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (480 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (480 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the exact direct determinant convolution at indices 488 through 495. -/
public theorem startDeterminantCoefficientCheck488To495 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (488 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (488 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 496 through 503 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck496To503 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (496 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (496 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the start-endpoint determinant agree with the
exact direct determinant convolution at indices 504 through 511. -/
public theorem startDeterminantCoefficientCheck504To511 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (504 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (504 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 512 through 519 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck512To519 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (512 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (512 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 528 through 535. -/
public theorem startDeterminantCoefficientCheck528To535 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (528 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (528 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree exactly with the direct determinant convolution at indices 536 through 543. -/
public theorem startDeterminantCoefficientCheck536To543 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (536 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (536 + i.val)) = true := by
  decide +kernel

end ADMM.UnitCircle.LowerCertificate.Determinant
