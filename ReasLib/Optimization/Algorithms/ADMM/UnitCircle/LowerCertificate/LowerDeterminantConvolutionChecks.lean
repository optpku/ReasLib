module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantConvolution
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentLookup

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

end ADMM.UnitCircle.LowerCertificate.Determinant
