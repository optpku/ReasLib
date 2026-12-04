/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantChebyshev
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.StartDeterminantCoefficients
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LowerDeterminantCoefficients
import ReasLib.Algebra.Polynomial.ChebyshevTree512Validity

/-!
# Power coefficients of the endpoint determinants

For each endpoint, the monomial coefficient is a weighted sum of first-kind
Chebyshev row entries. The sparse sum skips rows whose degree or parity forces
a zero coefficient and agrees with the direct sum. Multiplying both the stored
certificate numerators and their denominator by two expresses them in the Laurent
determinant normalization. The start constant coefficient is checked explicitly.
-/

@[expose] public section

set_option maxRecDepth 8192
set_option linter.style.longLine false

namespace ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial

/-- Scaling factor from the start determinant numerator table to the Laurent normalization. -/
def startScale : ℤ := 2

/-- The start determinant scaling factor is strictly positive. -/
theorem startScale_pos : 0 < startScale := by decide +kernel

/-- Scaling the start determinant table denominator gives the Laurent determinant denominator. -/
theorem startScale_denominator :
    startScale * Data.IntegerPolynomials.StartDeterminant.denominator = Determinant.determinantDenominator := by
  decide +kernel

/-- Integer power coefficient at index `j` in the start determinant’s weighted
Chebyshev expansion using the cache through degree 512. -/
def startLeftCoefficient (j : ℕ) : ℤ :=
  directChebCoefficient FirstKind512.tree.get 512
    startChebWeight j

/-- Integer power coefficient at index `j` in the start determinant's weighted
Chebyshev expansion, using cached rows through degree 512 with degree and parity guards. -/
def startSparseLeftCoefficient (j : ℕ) : ℤ :=
  sparseChebCoefficient FirstKind512.tree.get 512 startChebWeight j

/-- The sparse and direct weighted Chebyshev sums for the start determinant
give the same power coefficient at every index `j`. -/
theorem startSparseLeftCoefficient_eq (j : ℕ) :
    startSparseLeftCoefficient j = startLeftCoefficient j :=
  sparseChebCoefficient_eq FirstKind512.tree.get 512 _root_.Polynomial.Chebyshev.tree512_cache_valid
    512 (by rfl) startChebWeight j

/-- The stored start determinant numerator at index `j`, multiplied by the
start determinant scaling factor. -/
def startRightCoefficient (j : ℕ) : ℤ :=
  startScale * Data.IntegerPolynomials.StartDeterminant.coefficients.get j

set_option maxHeartbeats 5000000 in
/-- The constant power coefficient of the start determinant's weighted Chebyshev
expansion equals the stored numerator at index zero multiplied by `startScale`. -/
theorem startConstantCoefficient_eq : startLeftCoefficient 0 = startRightCoefficient 0 := by
  decide +kernel

/-- Scaling factor from the lower determinant numerator table to the Laurent normalization. -/
def lowerScale : ℤ := 2

/-- The lower determinant scaling factor is strictly positive. -/
theorem lowerScale_pos : 0 < lowerScale := by decide +kernel

/-- Scaling the lower determinant table denominator gives the Laurent determinant denominator. -/
theorem lowerScale_denominator :
    lowerScale * Data.IntegerPolynomials.LowerDeterminant.denominator = Determinant.determinantDenominator := by
  decide +kernel

/-- Integer power coefficient at index `j` in the lower determinant’s weighted
Chebyshev expansion using the cache through degree 512. -/
def lowerLeftCoefficient (j : ℕ) : ℤ :=
  directChebCoefficient FirstKind512.tree.get 512
    lowerChebWeight j

/-- Integer power coefficient at index `j` in the lower determinant's weighted
Chebyshev expansion, using cached rows through degree 512 with degree and parity guards. -/
def lowerSparseLeftCoefficient (j : ℕ) : ℤ :=
  sparseChebCoefficient FirstKind512.tree.get 512 lowerChebWeight j

/-- The sparse and direct weighted Chebyshev sums for the lower determinant
give the same power coefficient at every index `j`. -/
theorem lowerSparseLeftCoefficient_eq (j : ℕ) :
    lowerSparseLeftCoefficient j = lowerLeftCoefficient j :=
  sparseChebCoefficient_eq FirstKind512.tree.get 512 _root_.Polynomial.Chebyshev.tree512_cache_valid
    512 (by rfl) lowerChebWeight j

/-- The stored lower determinant numerator at index `j`, multiplied by the
lower determinant scaling factor. -/
def lowerRightCoefficient (j : ℕ) : ℤ :=
  lowerScale * Data.IntegerPolynomials.LowerDeterminant.coefficients.get j

end ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial
