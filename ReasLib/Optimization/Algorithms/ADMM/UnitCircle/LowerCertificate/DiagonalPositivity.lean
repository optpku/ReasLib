/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LeafPositivity
public import
  ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.NegOneToNegThreeQuarters
public import
  ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.NegThreeQuartersToNegHalf
public import
  ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.NegHalfToZero
public import
  ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.ZeroToHalf
public import
  ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.HalfToThreeQuarters
public import
  ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.ThreeQuartersToSevenEighths
public import
  ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.SevenEighthsToOne
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalPolynomial

/-!
# Strict positivity of the shifted diagonal on the unit circle

The seven Bernstein interval certificates establish strict positivity of the
diagonal test polynomial on $[-1,1]$. Evaluating at the real part of a point
on the complex unit circle then shows that the real part of the diagonal
Laurent quotient exceeds the margin \(\kappa\).
-/

public section

namespace ADMM.UnitCircle.LowerCertificate.Coverage

/-- The seven exact Bernstein certificates give strict positivity of the diagonal
polynomial at every real frequency in the closed interval `[-1, 1]`. -/
theorem diagonal_positive {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < Polynomial.Rat.evaluate Data.Diagonal x := by
  exact diagonal_eval_pos_of_leaves
    (fun _ hx ↦ Certificates.Diagonal00.positive (by simpa using hx))
    (fun _ hx ↦ Certificates.Diagonal01.positive (by simpa using hx))
    (fun _ hx ↦ Certificates.Diagonal02.positive (by simpa using hx))
    (fun _ hx ↦ Certificates.Diagonal03.positive (by simpa using hx))
    (fun _ hx ↦ Certificates.Diagonal04.positive (by simpa using hx))
    (fun _ hx ↦ Certificates.Diagonal05.positive (by simpa using hx))
    (fun _ hx ↦ Certificates.Diagonal06.positive (by simpa using hx))
    hx

end ADMM.UnitCircle.LowerCertificate.Coverage

namespace ADMM.UnitCircle.LowerCertificate

open Division

/-- The seven exact Bernstein certificates give strict positivity of the start
diagonal Laurent quotient's real part minus the fixed margin `ADMM.RefinedEndpoint.Data.kappa`
at every point on the unit circle, including the zero-frequency point `z = 1`. -/
theorem startDiagonal_margin_pos {z : ℂ} (hz : ‖z‖ = 1) :
    0 < (evaluateLaurent startDiagonalQuotient z).re -
      (ADMM.RefinedEndpoint.Data.kappa : ℝ) := by
  have hx : z.re ∈ Set.Icc (-1 : ℝ) 1 := by
    exact abs_le.mp (by simpa only [hz] using Complex.abs_re_le_norm z)
  have h := Coverage.diagonal_positive hx
  rw [eval_diagonal_eq_startDiagonalQuotient_sub_kappa] at h
  rw [evaluateLaurent_re _ hz]
  exact h

end ADMM.UnitCircle.LowerCertificate
