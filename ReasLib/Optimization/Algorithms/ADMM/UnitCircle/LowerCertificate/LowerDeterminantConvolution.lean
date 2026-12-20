/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantConvolution
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentLookup
import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantConvolutionChecks
import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantChecks
import Mathlib.Tactic.IntervalCases

/-!
# Shifted convolution for the lower determinant

Exact checks in blocks of eight, together with the final coefficient at index 1024,
identify all 1025 stored lower-endpoint Laurent numerators with the direct
convolution. Thus the stored list equals the determinant vector formed from the
diagonal, lower second-diagonal, and lower cross numerator lists.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.Determinant

set_option maxRecDepth 16384 in
/-- The stored lower-endpoint determinant numerators agree with the direct shifted convolution
on indices 24 through 31 by a bounded kernel computation of the exact coefficients. -/
theorem lowerCheck003 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (24 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (24 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The stored lower-endpoint integer Laurent determinant numerators agree with the direct
shifted convolution at indices 304 through 311 by bounded kernel computation. -/
theorem lowerDeterminantCoefficientCheck304To311 : ∀ i : Fin 8,
    (lowerDeterminantNumerators.getD (304 + i.val) 0 ==
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient
        (304 + i.val)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
/-- At each of the 1025 indices, the zero-default lookup of the stored lower-endpoint
integer determinant numerators equals the direct shifted convolution coefficient.
The coefficient checks form a complete partition into 128 blocks of eight (indices
0 through 1023) and the singleton at index 1024. -/
theorem lowerDeterminantCoefficients_eq_direct (i : Fin 1025) :
    lowerDeterminantNumerators.getD i.val 0 =
      directDeterminantCoefficient diagonalCoefficient lowerSecondCoefficient lowerCrossCoefficient i.val := by
  have hbound : i.val / 8 ≤ 128 := by omega
  interval_cases hq : i.val / 8
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck0To7 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 0 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck8To15 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 8 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck16To23 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 16 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerCheck003 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 24 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck32To39 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 32 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck40To47
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 40 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck48To55 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 48 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck56To63 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 56 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck64To71 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 64 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck72To79 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 72 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck80To87 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 80 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck88To95 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 88 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck96To103 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 96 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck104To111
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 104 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck112To119 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 112 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck120To127
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 120 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck128To135 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 128 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck136To143 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 136 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck144To151
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 144 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck152To159 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 152 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerCheck020 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 160 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck168To175 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 168 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck176To183 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 176 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck184To191 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 184 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck192To199 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 192 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck200To207 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 200 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck208To215 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 208 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck216To223
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 216 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck224To231 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 224 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck232To239 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 232 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck240To247 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 240 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck248To255 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 248 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck256To263 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 256 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck264To271 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 264 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck272To279 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 272 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck280To287 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 280 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck288To295 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 288 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck296To303 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 296 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck304To311 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 304 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck312To319
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 312 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck320To327
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 320 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck328To335 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 328 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck336To343 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 336 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck344To351 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 344 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck352To359
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 352 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck360To367 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 360 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck368To375 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 368 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck376To383 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 376 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck384To391
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 384 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck392To399
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 392 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck400To407 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 400 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck408To415
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 408 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck416To423 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 416 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck424To431 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 424 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck432To439 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 432 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck440To447 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 440 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck448To455
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 448 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck456To463 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 456 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck464To471 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 464 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (
      lowerDeterminantCoefficientCheck472To479 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 472 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck480To487 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 480 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck488To495 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 488 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck496To503 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 496 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck504To511 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 504 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck512To519 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 512 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck520To527
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 520 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck528To535 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 528 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck536To543 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 536 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck544To551
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 544 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck552To559 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 552 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck560To567 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 560 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck568To575 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 568 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck576To583 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 576 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck584To591 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 584 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck592To599 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 592 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck600To607 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 600 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck608To615 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 608 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck616To623 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 616 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck624To631
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 624 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck632To639 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 632 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck640To647 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 640 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck648To655 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 648 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck656To663 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 656 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck664To671 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 664 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck672To679 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 672 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck680To687 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 680 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck688To695 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 688 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck696To703 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 696 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck704To711 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 704 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck712To719 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 712 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck720To727 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 720 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck728To735 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 728 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck736To743 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 736 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck744To751 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 744 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck752To759 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 752 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck760To767 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 760 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck768To775 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 768 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck776To783 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 776 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck784To791 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 784 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck792To799
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 792 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck800To807 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 800 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck808To815 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 808 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck816To823
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 816 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck824To831 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 824 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck832To839 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 832 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h :=
      eq_of_beq (lowerDeterminantCoefficientCheck840To847 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 840 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck848To855 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 848 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck856To863 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 856 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck864To871 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 864 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck872To879 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 872 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck880To887 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 880 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck888To895 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 888 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck896To903 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 896 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (_root_.ADMM.UnitCircle.LowerCertificate.Determinant.lowerDeterminantCoefficientCheck904To911 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 904 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck912To919
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 912 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck920To927 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 920 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck928To935 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 928 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck936To943 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 936 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck944To951
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 944 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck952To959
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 952 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck960To967
      ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 960 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck968To975 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 968 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck976To983 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 976 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck984To991 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 984 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck992To999 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 992 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck1000To1007 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 1000 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq
      (lowerDeterminantCoefficientCheck1008To1015 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 1008 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck1016To1023 ⟨i.val % 8, by exact Nat.mod_lt _ (by decide)⟩)
    have he : 1016 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h
  · have h := eq_of_beq (lowerDeterminantCoefficientCheck1024 ⟨i.val % 8, by omega⟩)
    have he : 1024 + i.val % 8 = i.val := by omega
    simpa only [Fin.val_mk, he] using h

/-- The stored lower-endpoint integer determinant numerator list is exactly the shifted
determinant convolution of the fixed diagonal, lower second-diagonal, and lower cross
numerator lists. -/
theorem lowerDeterminantNumerators_eq_determinantVector : lowerDeterminantNumerators =
    determinantVector diagonalNumerators lowerSecondNumerators lowerCrossNumerators := by
  exact determinantVector_eq_of_coefficients lowerDeterminant_length diagonal_length
    lowerSecond_length lowerCross_length diagonalCoefficient_eq lowerSecondCoefficient_eq
    lowerCrossCoefficient_eq lowerDeterminantCoefficients_eq_direct

end ADMM.UnitCircle.LowerCertificate.Determinant
