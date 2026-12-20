/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LeafPositivity
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantBernstein
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantBernstein729
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantBernstein.NegThirtyOneThirtySeconds
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantBernstein.NegSevenEighths
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantBernstein.NegThreeQuarters
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantBernstein.NegElevenSixteenths
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantBernstein.NegFiveEighths
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantBernstein.FiveEighths
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantBernstein.ElevenSixteenths
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantBernstein.TwentyThreeThirtySeconds
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantBernstein.ThreeQuarters
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantBernstein.Interval22

/-!
# Lower determinant positivity on [-1, 1]

The strict positivity certificates for 24 closed subintervals cover the whole
frequency interval. Applying them to the rational lower determinant polynomial
gives a single strict positivity theorem for every real argument in `[-1, 1]`.
-/

public section

namespace ADMM.UnitCircle.LowerCertificate.Coverage

/-- The twenty-four exact Bernstein certificates give strict positivity of the lower
determinant polynomial at every real frequency in the closed interval `[-1, 1]`. -/
theorem lowerDeterminant_positive {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < Polynomial.Rat.evaluate Data.LowerDeterminant x := by
  exact lowerDeterminant_eval_pos_of_leaves
    (fun x hx ↦ Certificates.LowerDeterminant00.positive (by simpa only [div_one] using hx))
    (fun x hx ↦ Certificates.LowerDeterminant01.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant02.positive hx)
    (fun x hx ↦ LowerDeterminantBernstein.NegSevenEighths.positive hx)
    (fun x hx ↦ LowerDeterminantBernstein.NegThreeQuarters.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant05.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant06.positive hx)
    (fun x hx ↦ LowerDeterminantBernstein.NegElevenSixteenths.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant08.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant09.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant10.positive (by simpa only [div_one] using hx))
    (fun x hx ↦ Certificates.LowerDeterminant11.positive (by simpa only [div_one] using hx))
    (fun x hx ↦ Certificates.LowerDeterminant12.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant13.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant14.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant15.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant16.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant17.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant18.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant19.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant20.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant21.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant22.positive hx)
    (fun x hx ↦ Certificates.LowerDeterminant23.positive (by simpa only [div_one] using hx))
    hx

end ADMM.UnitCircle.LowerCertificate.Coverage
