/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantConvolution
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentLookup
import Mathlib.Tactic.IntervalCases

/-!
# Laurent convolution for the start determinant

Exact checks compare blocks of stored integer Laurent numerators with the
direct determinant convolution at the start endpoint. The convolution
multiplies the two diagonal coefficient lists and subtracts the cross-entry
product with reflected coefficients. Combining the block checks identifies
the full 1025-entry numerator list with the determinant convolution.
-/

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
determinant agree with the direct determinant convolution at indices 368 through 375. -/
public theorem startDeterminantCoefficientCheck368To375 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (368 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (368 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 376 through 383. -/
public theorem startDeterminantCoefficientCheck376To383 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (376 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (376 + i.val)) = true := by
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
determinant at indices 456 through 463 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck456To463 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (456 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (456 + i.val)) = true := by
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
/-- A bounded pure-kernel check that the stored start-endpoint integer Laurent numerators agree
with the direct shifted determinant convolution at indices 520 through 527. -/
public theorem startDeterminantCoefficientCheck520To527 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (520 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (520 + i.val)) = true := by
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

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 544 through 551. -/
public theorem startDeterminantCoefficientCheck544To551 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (544 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (544 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the start-endpoint determinant agree with the
direct determinant convolution at indices 552 through 559. -/
public theorem startDeterminantCoefficientCheck552To559 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (552 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (552 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 560 through 567. -/
public theorem startDeterminantCoefficientCheck560To567 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (560 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (560 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the start-endpoint determinant agree exactly
with the direct shifted determinant convolution at indices 568 through 575. -/
public theorem startDeterminantCoefficientCheck568To575 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (568 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (568 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 576 through 583,
using the fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck576To583 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (576 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (576 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored start-endpoint integer Laurent numerators at indices
584 through 591 agree with the exact direct determinant convolution of the diagonal, start
second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck584To591 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (584 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (584 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 592 through 599. -/
public theorem startDeterminantCoefficientCheck592To599 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (592 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (592 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the start-endpoint determinant at indices
600 through 607 agree with the direct determinant convolution of the fixed diagonal,
start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck600To607 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (600 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (600 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 608 through 615 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck608To615 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (608 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (608 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored start-endpoint integer Laurent numerators at indices 616 through 623
agree with the direct determinant convolution of the fixed diagonal, start second-diagonal,
and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck616To623 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (616 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (616 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the exact direct determinant convolution at indices 624 through 631. -/
public theorem startDeterminantCoefficientCheck624To631 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (624 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (624 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 632 through 639. -/
public theorem startDeterminantCoefficientCheck632To639 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (632 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (632 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 640 through 647. -/
public theorem startDeterminantCoefficientCheck640To647 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (640 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (640 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 648 through 655. -/
public theorem startDeterminantCoefficientCheck648To655 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (648 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (648 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 656 through 663 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck656To663 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (656 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (656 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 664 through 671 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck664To671 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (664 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (664 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 672 through 679. -/
public theorem startDeterminantCoefficientCheck672To679 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (672 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (672 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 680 through 687 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck680To687 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (680 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (680 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 688 through 695. -/
public theorem startDeterminantCoefficientCheck688To695 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (688 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (688 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 696 through 703. -/
public theorem startDeterminantCoefficientCheck696To703 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (696 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (696 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree exactly with the direct determinant convolution at indices 704 through 711. -/
public theorem startDeterminantCoefficientCheck704To711 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (704 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (704 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 712 through 719. -/
public theorem startDeterminantCoefficientCheck712To719 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (712 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (712 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 720 through 727. -/
public theorem startDeterminantCoefficientCheck720To727 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (720 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (720 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 728 through 735 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck728To735 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (728 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (728 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree at indices 736 through 743 with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck736To743 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (736 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (736 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 744 through 751. -/
public theorem startDeterminantCoefficientCheck744To751 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (744 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (744 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored start-endpoint integer Laurent numerators agree
with the direct determinant convolution at indices 752 through 759. -/
public theorem startDeterminantCoefficientCheck752To759 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (752 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (752 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 760 through 767. -/
public theorem startDeterminantCoefficientCheck760To767 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (760 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (760 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 768 through 775 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck768To775 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (768 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (768 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored start-endpoint integer Laurent numerators at indices
776 through 783 agree with the direct determinant convolution of the diagonal, start second-diagonal,
and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck776To783 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (776 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (776 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 784 through 791. -/
public theorem startDeterminantCoefficientCheck784To791 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (784 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (784 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 792 through 799. -/
public theorem startDeterminantCoefficientCheck792To799 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (792 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (792 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 800 through 807. -/
public theorem startDeterminantCoefficientCheck800To807 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (800 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (800 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored start-endpoint integer Laurent numerators at indices
808 through 815 agree with the direct determinant convolution of the fixed diagonal, start
second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck808To815 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (808 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (808 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 816 through 823. -/
public theorem startDeterminantCoefficientCheck816To823 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (816 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (816 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the exact direct determinant convolution at indices 824 through 831. -/
public theorem startDeterminantCoefficientCheck824To831 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (824 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (824 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded pure-kernel check that the stored start-endpoint integer Laurent numerators
at indices 832 through 839 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck832To839 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (832 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (832 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the start-endpoint determinant agree with
the direct determinant convolution at indices 840 through 847, as verified by a bounded
kernel check. -/
public theorem startDeterminantCoefficientCheck840To847 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (840 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (840 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored start-endpoint integer Laurent numerators at indices
848 through 855 agree with the direct determinant convolution of the fixed diagonal, start
second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck848To855 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (848 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (848 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored start-endpoint integer Laurent numerators agree with
the direct determinant convolution at list indices 856 through 863. -/
public theorem startDeterminantCoefficientCheck856To863 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (856 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (856 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored start-endpoint integer Laurent numerators agree
with the direct determinant convolution at indices 864 through 871. -/
public theorem startDeterminantCoefficientCheck864To871 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (864 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (864 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the start-endpoint determinant at indices
872 through 879 agree with the direct determinant convolution of the fixed diagonal,
start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck872To879 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (872 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (872 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored start-endpoint determinant numerators agree with the direct determinant
convolution at indices 880 through 887. -/
public theorem startDeterminantCoefficientCheck880To887 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (880 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (880 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored start-endpoint integer Laurent numerators
at indices 888 through 895 agree with the direct determinant convolution of the fixed
diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck888To895 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (888 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (888 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree exactly with the direct determinant convolution at indices 896 through 903. -/
public theorem startDeterminantCoefficientCheck896To903 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (896 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (896 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 904 through 911. -/
public theorem startDeterminantCoefficientCheck904To911 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (904 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (904 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 912 through 919. -/
public theorem startDeterminantCoefficientCheck912To919 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (912 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (912 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 920 through 927. -/
public theorem startDeterminantCoefficientCheck920To927 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (920 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (920 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 928 through 935. -/
public theorem startDeterminantCoefficientCheck928To935 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (928 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (928 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 936 through 943. -/
public theorem startDeterminantCoefficientCheck936To943 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (936 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (936 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 944 through 951 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck944To951 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (944 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (944 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored integer Laurent numerators of the start-endpoint determinant at indices
952 through 959 agree with the direct determinant convolution of the fixed diagonal,
start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck952To959 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (952 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (952 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored start-endpoint integer Laurent numerators at
indices 960 through 967 agree with the direct determinant convolution of the fixed
diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck960To967 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (960 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (960 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution of the fixed diagonal, start
second-diagonal, and start cross coefficient lookups at indices 968 through 975. -/
public theorem startDeterminantCoefficientCheck968To975 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (968 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (968 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the shifted start-endpoint
determinant at indices 976 through 983 agree with the direct integer convolution of the fixed
diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck976To983 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (976 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (976 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 984 through 991. -/
public theorem startDeterminantCoefficientCheck984To991 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (984 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (984 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 992 through 999 agree with the direct shifted convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck992To999 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (992 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (992 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct determinant convolution at indices 1000 through 1007. -/
public theorem startDeterminantCoefficientCheck1000To1007 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (1000 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (1000 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant agree with the direct integer determinant convolution at indices 1008 through 1015. -/
public theorem startDeterminantCoefficientCheck1008To1015 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (1008 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (1008 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerators of the start-endpoint
determinant at indices 1016 through 1023 agree with the direct determinant convolution of the
fixed diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck1016To1023 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (1016 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (1016 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A bounded kernel check that the stored integer Laurent numerator of the start-endpoint
determinant at index 1024 agrees with the direct determinant convolution of the fixed
diagonal, start second-diagonal, and start cross coefficient lookups. -/
public theorem startDeterminantCoefficientCheck1024 : ∀ i : Fin 1,
    (startDeterminantNumerators.getD (1024 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (1024 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The start determinant numerators agree with the direct convolution at indices 248 through 255. -/
public theorem startDeterminantCoefficientCheck248To255 : ∀ i : Fin 8,
    (startDeterminantNumerators.getD (248 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient
        (248 + i.val)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
/-- At each of the 1025 indices of the start-endpoint determinant vector, the stored integer
Laurent numerator with default zero equals the direct determinant convolution coefficient.
A fixed complete partition covers all the indices. -/
public theorem startDeterminantCoefficients_eq_direct (i : Fin 1025) :
    startDeterminantNumerators.getD i.val 0 =
      directDeterminantCoefficient diagonalCoefficient startSecondCoefficient startCrossCoefficient i.val := by
  have hbound : i.val / 8 ≤ 128 := by omega
  interval_cases hq : i.val / 8
  · have h := eq_of_beq (startDeterminantCoefficientCheck0To7 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 0 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck8To15 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 8 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck16To23 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 16 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck24To31 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 24 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck32To39 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 32 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck40To47 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 40 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck48To55
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 48 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck56To63 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 56 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck64To71 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 64 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck72To79 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 72 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck80To87 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 80 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck88To95 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 88 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck96To103 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 96 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck104To111 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 104 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck112To119 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 112 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck120To127 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 120 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck128To135 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 128 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck136To143 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 136 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck144To151 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 144 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck152To159 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 152 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck160To167 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 160 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck168To175
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 168 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck176To183 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 176 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck184To191 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 184 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck192To199 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 192 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck200To207 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 200 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck208To215 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 208 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck216To223 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 216 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck224To231 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 224 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck232To239 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 232 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck240To247 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 240 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (_root_.ADMM.UnitCircle.LowerCertificate.Determinant.startDeterminantCoefficientCheck248To255 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 248 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck256To263 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 256 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck264To271 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 264 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck272To279 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 272 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck280To287 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 280 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck288To295 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 288 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck296To303 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 296 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck304To311 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 304 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startCheck039 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 312 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck320To327 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 320 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck328To335 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 328 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck336To343
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 336 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck344To351 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 344 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck352To359 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 352 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck360To367
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 360 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck368To375 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 368 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck376To383 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 376 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck384To391 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 384 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck392To399 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 392 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck400To407 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 400 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck408To415 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 408 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck416To423 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 416 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck424To431 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 424 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck432To439 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 432 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck440To447 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 440 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck448To455 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 448 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck456To463 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 456 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck464To471 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 464 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck472To479
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 472 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck480To487 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 480 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck488To495 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 488 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck496To503 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 496 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck504To511 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 504 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck512To519
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 512 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck520To527 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 520 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck528To535 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 528 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck536To543 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 536 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck544To551 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 544 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck552To559 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 552 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck560To567 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 560 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck568To575 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 568 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck576To583 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 576 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck584To591 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 584 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck592To599 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 592 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck600To607 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 600 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck608To615 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 608 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck616To623 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 616 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck624To631 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 624 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck632To639 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 632 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck640To647 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 640 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck648To655 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 648 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck656To663 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 656 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck664To671 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 664 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck672To679
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 672 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck680To687 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 680 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck688To695 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 688 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck696To703
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 696 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck704To711 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 704 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck712To719
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 712 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck720To727 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 720 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h :=
      eq_of_beq (startDeterminantCoefficientCheck728To735 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 728 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck736To743 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 736 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck744To751
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 744 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck752To759
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 752 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck760To767 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 760 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck768To775
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 768 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck776To783 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 776 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck784To791 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 784 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (
      startDeterminantCoefficientCheck792To799 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 792 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck800To807
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 800 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck808To815 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 808 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck816To823 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 816 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck824To831 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 824 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck832To839
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 832 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck840To847 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 840 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck848To855 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 848 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck856To863 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 856 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck864To871 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 864 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck872To879 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 872 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck880To887 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 880 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck888To895 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 888 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck896To903 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 896 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck904To911 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 904 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck912To919 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 912 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck920To927 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 920 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (startDeterminantCoefficientCheck928To935 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 928 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck936To943
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 936 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck944To951 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 944 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck952To959
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 952 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck960To967
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 960 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck968To975 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 968 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck976To983
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 976 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck984To991 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 984 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck992To999 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 992 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck1000To1007
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 1000 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck1008To1015
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 1008 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck1016To1023 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 1016 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (startDeterminantCoefficientCheck1024 ⟨i.val % 8, by omega⟩)
    have he : 1024 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h

/-- The stored start-endpoint integer Laurent numerator list is the determinant convolution
of the diagonal, start second-diagonal, and start cross numerator lists. -/
public theorem startDeterminantNumerators_eq_determinantVector : startDeterminantNumerators =
    determinantVector diagonalNumerators startSecondNumerators startCrossNumerators := by
  exact determinantVector_eq_of_coefficients startDeterminant_length diagonal_length
    startSecond_length startCross_length diagonalCoefficient_eq startSecondCoefficient_eq
    startCrossCoefficient_eq startDeterminantCoefficients_eq_direct

end ADMM.UnitCircle.LowerCertificate.Determinant
