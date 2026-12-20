/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LeafPositivity
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.StartDeterminantBernstein

/-!
# Start determinant positivity on [-1, 1]

Nine exact Bernstein certificates prove strict positivity on closed dyadic
subintervals that cover `[-1, 1]`. Combining them yields strict positivity
of the rational start determinant polynomial on the full interval, including
the endpoints.
-/

public section

namespace ADMM.UnitCircle.LowerCertificate.Coverage

/-- The nine exact Bernstein certificates give strict positivity of the start determinant
polynomial at every real frequency in the closed interval `[-1, 1]`. -/
theorem startDeterminant_positive {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < Polynomial.Rat.evaluate Data.StartDeterminant x := by
  exact startDeterminant_eval_pos_of_leaves
    (fun x hx ↦ Certificates.StartDeterminant00.positive (by simpa using hx))
    (fun x hx ↦ Certificates.StartDeterminant01.positive (by simpa using hx))
    (fun x hx ↦ Certificates.StartDeterminant02.positive (by simpa using hx))
    (fun x hx ↦ Certificates.StartDeterminant03.positive (by simpa using hx))
    (fun x hx ↦ Certificates.StartDeterminant04.positive (by simpa using hx))
    (fun x hx ↦ Certificates.StartDeterminant05.positive (by simpa using hx))
    (fun x hx ↦ Certificates.StartDeterminant06.positive (by simpa using hx))
    (fun x hx ↦ Certificates.StartDeterminant07.positive (by simpa using hx))
    (fun x hx ↦ Certificates.StartDeterminant08.positive (by simpa using hx))
    hx

end ADMM.UnitCircle.LowerCertificate.Coverage
