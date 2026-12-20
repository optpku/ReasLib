/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantConvolution
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentLookup

/-!
# Laurent coefficient checks for the lower determinant

The checked blocks compare the stored integer Laurent numerators of the lower
endpoint determinant with the direct convolution of the two diagonal entries
minus the convolution of the cross entry with its reflection. The block
equalities provide exact coefficient checks for the stored determinant.
-/

namespace ADMM.UnitCircle.LowerCertificate.Determinant

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 0 through 7. -/
public theorem lowerDeterminantCoefficientCheck0To7 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (0 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (0 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 8 through 15. -/
public theorem lowerDeterminantCoefficientCheck8To15 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (8 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (8 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 16 through 23. -/
public theorem lowerDeterminantCoefficientCheck16To23 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (16 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (16 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators at indices 768 through 775 agree with
the direct determinant convolution of the fixed lower-endpoint coefficient lookups. -/
public theorem lowerDeterminantCoefficientCheck768To775 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (768 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (768 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution of the fixed coefficient lookups
at indices 32 through 39. -/
public theorem lowerDeterminantCoefficientCheck32To39 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (32 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (32 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 40 through 47. -/
public theorem lowerDeterminantCoefficientCheck40To47 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (40 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (40 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 48 through 55. -/
public theorem lowerDeterminantCoefficientCheck48To55 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (48 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (48 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the lower-endpoint determinant agree with the
direct shifted convolution of the fixed diagonal, lower second-diagonal, and lower cross
coefficient lookups at indices 56 through 63. -/
public theorem lowerDeterminantCoefficientCheck56To63 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (56 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (56 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 64 through 71. -/
public theorem lowerDeterminantCoefficientCheck64To71 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (64 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (64 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 72 through 79. -/
public theorem lowerDeterminantCoefficientCheck72To79 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (72 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (72 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 80 through 87. -/
public theorem lowerDeterminantCoefficientCheck80To87 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (80 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (80 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 88 through 95. -/
public theorem lowerDeterminantCoefficientCheck88To95 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (88 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (88 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 96 through 103. -/
public theorem lowerDeterminantCoefficientCheck96To103 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (96 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (96 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 104 through 111. -/
public theorem lowerDeterminantCoefficientCheck104To111 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (104 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (104 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 112 through 119. -/
public theorem lowerDeterminantCoefficientCheck112To119 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (112 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (112 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 120 through 127. -/
public theorem lowerDeterminantCoefficientCheck120To127 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (120 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (120 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 128 through 135. -/
public theorem lowerDeterminantCoefficientCheck128To135 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (128 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (128 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded exact kernel computation verifies that the stored integer Laurent numerators of
the lower-endpoint determinant agree with the direct determinant convolution at indices
136 through 143. -/
public theorem lowerDeterminantCoefficientCheck136To143 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (136 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (136 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct convolution of the fixed diagonal, lower second-diagonal,
and lower cross coefficients at zero-based indices 144 through 151. -/
public theorem lowerDeterminantCoefficientCheck144To151 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (144 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (144 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 152 through 159. -/
public theorem lowerDeterminantCoefficientCheck152To159 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (152 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (152 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 168 through 175. -/
public theorem lowerDeterminantCoefficientCheck168To175 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (168 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (168 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 176 through 183. -/
public theorem lowerDeterminantCoefficientCheck176To183 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (176 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (176 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 184 through 191. -/
public theorem lowerDeterminantCoefficientCheck184To191 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (184 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (184 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- At indices 192 through 199, the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution of the fixed diagonal, lower
second-diagonal, and lower cross coefficient lookups. -/
public theorem lowerDeterminantCoefficientCheck192To199 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (192 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (192 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 200 through 207. -/
public theorem lowerDeterminantCoefficientCheck200To207 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (200 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (200 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the exact direct determinant convolution at indices 208 through 215. -/
public theorem lowerDeterminantCoefficientCheck208To215 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (208 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (208 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 216 through 223. -/
public theorem lowerDeterminantCoefficientCheck216To223 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (216 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (216 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 224 through 231. -/
public theorem lowerDeterminantCoefficientCheck224To231 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (224 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (224 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 232 through 239. -/
public theorem lowerDeterminantCoefficientCheck232To239 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (232 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (232 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 240 through 247. -/
public theorem lowerDeterminantCoefficientCheck240To247 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (240 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (240 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the
lower-endpoint determinant agree with the direct determinant convolution at indices
248 through 255. -/
public theorem lowerDeterminantCoefficientCheck248To255 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (248 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (248 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant at indices 256 through 263 agree with the direct determinant convolution of the
fixed diagonal, lower second-diagonal, and lower cross coefficient lookups. -/
public theorem lowerDeterminantCoefficientCheck256To263 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (256 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (256 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 264 through 271. -/
public theorem lowerDeterminantCoefficientCheck264To271 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (264 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (264 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the lower-endpoint determinant agree with
the direct determinant convolution at indices 272 through 279. -/
public theorem lowerDeterminantCoefficientCheck272To279 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (272 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (272 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored lower-endpoint integer Laurent determinant
numerators agree with the direct shifted determinant convolution at indices 280 through 287. -/
public theorem lowerDeterminantCoefficientCheck280To287 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (280 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (280 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the lower-endpoint determinant agree with the
direct determinant convolution at indices 288 through 295. -/
public theorem lowerDeterminantCoefficientCheck288To295 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (288 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (288 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 296 through 303. -/
public theorem lowerDeterminantCoefficientCheck296To303 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (296 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (296 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 312 through 319. -/
public theorem lowerDeterminantCoefficientCheck312To319 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (312 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (312 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel computation checks that the stored integer Laurent numerators of the
lower-endpoint determinant agree exactly with the direct determinant convolution at indices
320 through 327. -/
public theorem lowerDeterminantCoefficientCheck320To327 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (320 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (320 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators agree with the direct
lower-endpoint determinant convolution at indices 336 through 343. -/
public theorem lowerDeterminantCoefficientCheck336To343 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (336 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (336 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 344 through 351. -/
public theorem lowerDeterminantCoefficientCheck344To351 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (344 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (344 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 352 through 359. -/
public theorem lowerDeterminantCoefficientCheck352To359 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (352 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (352 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the shifted
lower-endpoint determinant agree with the direct determinant convolution at indices
360 through 367. -/
public theorem lowerDeterminantCoefficientCheck360To367 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (360 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (360 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 368 through 375. -/
public theorem lowerDeterminantCoefficientCheck368To375 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (368 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (368 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 376 through 383. -/
public theorem lowerDeterminantCoefficientCheck376To383 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (376 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (376 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the exact direct determinant convolution at indices 384 through 391. -/
public theorem lowerDeterminantCoefficientCheck384To391 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (384 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (384 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 392 through 399. -/
public theorem lowerDeterminantCoefficientCheck392To399 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (392 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (392 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 400 through 407. -/
public theorem lowerDeterminantCoefficientCheck400To407 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (400 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (400 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 408 through 415. -/
public theorem lowerDeterminantCoefficientCheck408To415 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (408 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (408 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 416 through 423. -/
public theorem lowerDeterminantCoefficientCheck416To423 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (416 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (416 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 424 through 431. -/
public theorem lowerDeterminantCoefficientCheck424To431 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (424 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (424 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 432 through 439. -/
public theorem lowerDeterminantCoefficientCheck432To439 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (432 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (432 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 440 through 447. -/
public theorem lowerDeterminantCoefficientCheck440To447 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (440 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (440 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 448 through 455. -/
public theorem lowerDeterminantCoefficientCheck448To455 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (448 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (448 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 456 through 463. -/
public theorem lowerDeterminantCoefficientCheck456To463 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (456 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (456 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 464 through 471. -/
public theorem lowerDeterminantCoefficientCheck464To471 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (464 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (464 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored lower-endpoint integer Laurent numerators at
indices 472 through 479 agree with the direct determinant convolution of the fixed diagonal,
lower second-diagonal, and lower cross coefficient lookups. -/
public theorem lowerDeterminantCoefficientCheck472To479 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (472 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (472 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 480 through 487. -/
public theorem lowerDeterminantCoefficientCheck480To487 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (480 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (480 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 488 through 495. -/
public theorem lowerDeterminantCoefficientCheck488To495 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (488 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (488 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct convolution of the diagonal, lower second-diagonal, and lower
cross coefficient lookups at indices 496 through 503. -/
public theorem lowerDeterminantCoefficientCheck496To503 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (496 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (496 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 504 through 511. -/
public theorem lowerDeterminantCoefficientCheck504To511 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (504 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (504 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 512 through 519. -/
public theorem lowerDeterminantCoefficientCheck512To519 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (512 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (512 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the lower-endpoint determinant agree with the
direct shifted determinant convolution at indices 520 through 527. -/
public theorem lowerDeterminantCoefficientCheck520To527 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (520 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (520 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 528 through 535. -/
public theorem lowerDeterminantCoefficientCheck528To535 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (528 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (528 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree exactly with the direct determinant convolution at indices 536 through 543. -/
public theorem lowerDeterminantCoefficientCheck536To543 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (536 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (536 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored lower-endpoint integer Laurent numerators at
indices 544 through 551 agree with the direct shifted determinant convolution of the fixed
coefficient lookups. -/
public theorem lowerDeterminantCoefficientCheck544To551 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (544 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (544 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 552 through 559. -/
public theorem lowerDeterminantCoefficientCheck552To559 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (552 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (552 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 560 through 567. -/
public theorem lowerDeterminantCoefficientCheck560To567 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (560 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (560 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 568 through 575. -/
public theorem lowerDeterminantCoefficientCheck568To575 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (568 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (568 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant at indices 576 through 583 agree with the direct determinant convolution of the
fixed diagonal, lower second-diagonal, and lower cross coefficient lookups. -/
public theorem lowerDeterminantCoefficientCheck576To583 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (576 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (576 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the exact direct determinant convolution at indices 584 through 591. -/
public theorem lowerDeterminantCoefficientCheck584To591 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (584 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (584 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at zero-based indices 592 through 599. -/
public theorem lowerDeterminantCoefficientCheck592To599 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (592 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (592 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 600 through 607. -/
public theorem lowerDeterminantCoefficientCheck600To607 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (600 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (600 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 608 through 615. -/
public theorem lowerDeterminantCoefficientCheck608To615 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (608 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (608 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the lower-endpoint determinant agree with the
direct shifted determinant convolution at zero-based indices 616 through 623. -/
public theorem lowerDeterminantCoefficientCheck616To623 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (616 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (616 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 624 through 631. -/
public theorem lowerDeterminantCoefficientCheck624To631 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (624 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (624 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored lower-endpoint integer Laurent determinant numerators
agree exactly with the direct determinant convolution of the fixed coefficient lookups at
indices 632 through 639. -/
public theorem lowerDeterminantCoefficientCheck632To639 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (632 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (632 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 640 through 647. -/
public theorem lowerDeterminantCoefficientCheck640To647 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (640 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (640 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored lower-endpoint integer Laurent determinant numerators
agree with the direct convolution of the fixed diagonal, lower second-diagonal, and lower
cross coefficient lookups at indices 648 through 655. -/
public theorem lowerDeterminantCoefficientCheck648To655 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (648 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (648 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 656 through 663. -/
public theorem lowerDeterminantCoefficientCheck656To663 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (656 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (656 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel computation verifies that the stored integer Laurent numerators of the
lower-endpoint determinant agree with the direct shifted determinant convolution at indices
664 through 671. -/
public theorem lowerDeterminantCoefficientCheck664To671 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (664 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (664 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the lower-endpoint determinant at indices
672 through 679 agree with the direct determinant convolution of the fixed coefficient lookups. -/
public theorem lowerDeterminantCoefficientCheck672To679 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (672 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (672 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 680 through 687. -/
public theorem lowerDeterminantCoefficientCheck680To687 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (680 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (680 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 688 through 695. -/
public theorem lowerDeterminantCoefficientCheck688To695 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (688 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (688 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 696 through 703. -/
public theorem lowerDeterminantCoefficientCheck696To703 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (696 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (696 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 704 through 711. -/
public theorem lowerDeterminantCoefficientCheck704To711 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (704 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (704 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 712 through 719. -/
public theorem lowerDeterminantCoefficientCheck712To719 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (712 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (712 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored lower-endpoint integer Laurent numerators agree with the direct shifted
determinant convolution at indices 720 through 727. -/
public theorem lowerDeterminantCoefficientCheck720To727 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (720 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (720 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 728 through 735. -/
public theorem lowerDeterminantCoefficientCheck728To735 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (728 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (728 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored lower-endpoint integer Laurent numerators
agree with the direct shifted determinant convolution at indices 736 through 743. -/
public theorem lowerDeterminantCoefficientCheck736To743 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (736 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (736 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 744 through 751. -/
public theorem lowerDeterminantCoefficientCheck744To751 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (744 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (744 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators at indices 752 through 759 agree with
the direct determinant convolution of the fixed lower-endpoint coefficient lookups. -/
public theorem lowerDeterminantCoefficientCheck752To759 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (752 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (752 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution of the fixed diagonal, lower
second-diagonal, and lower cross coefficient lookups at indices 760 through 767. -/
public theorem lowerDeterminantCoefficientCheck760To767 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (760 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (760 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored lower-endpoint integer Laurent determinant
numerators agree with the direct determinant convolution of the fixed diagonal, lower
second-diagonal, and lower cross coefficient lookups at indices 776 through 783. -/
public theorem lowerDeterminantCoefficientCheck776To783 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (776 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (776 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution of the fixed coefficient lookups
at indices 784 through 791. -/
public theorem lowerDeterminantCoefficientCheck784To791 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (784 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (784 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 792 through 799. -/
public theorem lowerDeterminantCoefficientCheck792To799 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (792 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (792 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the lower-endpoint determinant agree with the exact
direct determinant convolution at indices 800 through 807. -/
public theorem lowerDeterminantCoefficientCheck800To807 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (800 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (800 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the lower-endpoint determinant agree with
the exact direct determinant convolution at indices 808 through 815. -/
public theorem lowerDeterminantCoefficientCheck808To815 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (808 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (808 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 816 through 823. -/
public theorem lowerDeterminantCoefficientCheck816To823 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (816 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (816 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 824 through 831. -/
public theorem lowerDeterminantCoefficientCheck824To831 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (824 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (824 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 832 through 839. -/
public theorem lowerDeterminantCoefficientCheck832To839 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (832 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (832 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree exactly with the direct determinant convolution at indices 840 through 847. -/
public theorem lowerDeterminantCoefficientCheck840To847 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (840 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (840 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 848 through 855. -/
public theorem lowerDeterminantCoefficientCheck848To855 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (848 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (848 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the exact direct determinant convolution at indices 856 through 863. -/
public theorem lowerDeterminantCoefficientCheck856To863 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (856 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (856 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 864 through 871. -/
public theorem lowerDeterminantCoefficientCheck864To871 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (864 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (864 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 872 through 879. -/
public theorem lowerDeterminantCoefficientCheck872To879 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (872 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (872 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at zero-based indices
880 through 887. -/
public theorem lowerDeterminantCoefficientCheck880To887 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (880 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (880 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 888 through 895. -/
public theorem lowerDeterminantCoefficientCheck888To895 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (888 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (888 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the lower-endpoint determinant agree with the
direct determinant convolution at indices 896 through 903. -/
public theorem lowerDeterminantCoefficientCheck896To903 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (896 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (896 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 912 through 919. -/
public theorem lowerDeterminantCoefficientCheck912To919 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (912 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (912 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 920 through 927. -/
public theorem lowerDeterminantCoefficientCheck920To927 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (920 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (920 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 928 through 935. -/
public theorem lowerDeterminantCoefficientCheck928To935 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (928 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (928 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 936 through 943. -/
public theorem lowerDeterminantCoefficientCheck936To943 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (936 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (936 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 944 through 951. -/
public theorem lowerDeterminantCoefficientCheck944To951 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (944 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (944 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel computation verifies that the stored integer Laurent numerators of the
lower-endpoint determinant agree with the exact direct shifted determinant convolution at
indices 952 through 959. -/
public theorem lowerDeterminantCoefficientCheck952To959 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (952 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (952 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the
lower-endpoint determinant agree with the direct determinant convolution at indices
960 through 967. -/
public theorem lowerDeterminantCoefficientCheck960To967 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (960 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (960 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 968 through 975. -/
public theorem lowerDeterminantCoefficientCheck968To975 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (968 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (968 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct shifted determinant convolution at indices 976 through 983. -/
public theorem lowerDeterminantCoefficientCheck976To983 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (976 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (976 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored lower-endpoint integer Laurent determinant numerators
agree with the direct shifted determinant convolution at indices 984 through 991. -/
public theorem lowerDeterminantCoefficientCheck984To991 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (984 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (984 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant at indices 992 through 999 agree with the direct determinant convolution of
the fixed diagonal, second-diagonal, and cross coefficient lookups. -/
public theorem lowerDeterminantCoefficientCheck992To999 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (992 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (992 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored lower-endpoint integer Laurent numerators at indices 1008 through 1015
agree with the direct determinant convolution of the diagonal, lower second-diagonal,
and lower cross coefficient lookups. -/
public theorem lowerDeterminantCoefficientCheck1008To1015 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (1008 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (1008 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the lower-endpoint
determinant agree with the direct determinant convolution at indices 1016 through 1023. -/
public theorem lowerDeterminantCoefficientCheck1016To1023 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (1016 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (1016 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel computation checks that the stored integer Laurent numerator
of the lower-endpoint determinant agrees with the direct determinant convolution
at index 1024. -/
public theorem lowerDeterminantCoefficientCheck1024 : ∀ i : Fin 1,
    (lowerDeterminantNumerators.getD (1024 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (1024 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The lower determinant numerators agree with the direct convolution at indices 904 through 911. -/
public theorem lowerDeterminantCoefficientCheck904To911 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (904 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (904 + i.val)) = true := by
  decide +kernel

end ADMM.UnitCircle.LowerCertificate.Determinant
