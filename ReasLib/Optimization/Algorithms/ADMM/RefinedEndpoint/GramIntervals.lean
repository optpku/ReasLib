/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.RootCertificate
public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.RationalData
public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Integer Gram intervals for the period-1024 Fourier data

For each pair of vertex types and each lag, the Gram numerator interval sums the
real and imaginary contributions of the Fourier modes using rectangles for the
roots of unity. The Nyquist mode contributes once and the other modes contribute
twice. All entries use the same positive denominator.

Sparse signed integer coefficients express the two support normals at the
rational upper test factor, the comparisons with the origin and other phases,
and the scaled multiplier displacement. Bilinear interval sums evaluate the
support pairings and the squared norm of the displacement.
-/

@[expose] public section

namespace ConsensusADMM.RefinedEndpoint.Certificate

open ADMM.RefinedEndpoint.Data

/-- Integer numerator of the cosine coefficient for one Gram entry.
`false` selects eta, `true` selects the scaled multiplier. -/
def coefficientRe (a b : Bool) (f : FourierFactor) : ℤ :=
  if a then
    if b then f.wRe ^ 2 + f.wIm ^ 2 else f.etaRe * f.wRe + f.etaIm * f.wIm
  else if b then f.etaRe * f.wRe + f.etaIm * f.wIm
  else f.etaRe ^ 2 + f.etaIm ^ 2

/-- Integer sine coefficient for one Gram entry. Swapping the blocks conjugates the
coefficient by negating its sine component. -/
def coefficientIm (a b : Bool) (f : FourierFactor) : ℤ :=
  if a = b then 0
  else if a then -(f.etaIm * f.wRe - f.etaRe * f.wIm)
  else f.etaIm * f.wRe - f.etaRe * f.wIm

/-- Integer Fourier multiplicity, equal to one at the Nyquist mode 512 and two otherwise. -/
def modeMultiplicity (f : FourierFactor) : ℤ := if f.mode = 512 then 1 else 2

/-- One exact integer interval contribution on the shared denominator. -/
def gramTerm (a b : Bool) (d : ℕ) (f : FourierFactor) : IntInterval :=
  let R := rawRootBox ((f.mode * d) % 1024)
  IntInterval.scale (modeMultiplicity f)
    ((IntInterval.scale (coefficientRe a b f) R.re).add
      (IntInterval.scale (coefficientIm a b f) R.im))

/-- An entirely integer interpretation of a circulant Gram row. -/
def gramNumerator (a b : Bool) (d : ℕ) : IntInterval :=
  IntInterval.sum (fourierFactors.map (gramTerm a b d))

/-- The common integer denominator for the period-1024 Gram intervals. -/
def gramDenominator : ℤ := 1024 * (denominator : ℤ) ^ 2 * grid

/-- The common denominator used to interpret the Gram intervals is strictly positive. -/
theorem gramDenominator_pos : 0 < gramDenominator := by
  norm_num [gramDenominator, denominator, grid]

/-- A positive integer lower numerator at the common Gram denominator
certifies strict positivity of the enclosed real quantity. -/
theorem pos_of_gramInterval_lower_pos {I : IntInterval} {x : ℝ}
    (hx : (I.toRat gramDenominator).Contains x) (hI : 0 < I.lower) : 0 < x := by
  apply hx.positive
  change 0 < (I.lower : ℚ) / (gramDenominator : ℚ)
  exact div_pos (by exact_mod_cast hI) (by exact_mod_cast gramDenominator_pos)

/-- Integer interval numerator for a Gram entry at any two natural indices. The intended
encoding uses indices 0 through 1023 for eta and 1024 through 2047 for scaled multipliers. -/
def gramEntryNumerator (i j : ℕ) : IntInterval :=
  gramNumerator (decide (1024 ≤ i)) (decide (1024 ≤ j))
    ((j % 1024 + 1024 - i % 1024) % 1024)

/-- A sparse vector represented by an ordered list of natural indices and integer weights. -/
abbrev SparseVector := List (ℕ × ℤ)

/-- Compute an integer interval for the sparse bilinear pairing on the common positive Gram
denominator, summing a scaled entry for each pair of list terms. -/
def pairNumerator (A B : SparseVector) : IntInterval :=
  IntInterval.sum (A.map fun a ↦ IntInterval.sum (B.map fun b ↦
    IntInterval.scale (a.2 * b.2) (gramEntryNumerator a.1 b.1)))

/-- The integer numerator of the exact upper ADMM test factor. -/
def upperNumerator : ℤ := 47172066094067
/-- The integer denominator of the exact upper ADMM test factor. -/
def upperDenominator : ℤ := 25000000000000

/-- The denominator of the upper ADMM test factor is strictly positive. -/
theorem upperDenominator_pos : 0 < upperDenominator := by decide

/-- The upper ADMM test factor is the real quotient of its integer numerator and denominator. -/
theorem upper_quotient : ADMM.RefinedEndpoint.upper =
    (upperNumerator : ℝ) / (upperDenominator : ℝ) := by
  norm_num [ADMM.RefinedEndpoint.upper, upperNumerator, upperDenominator]

/-- Multiplying the upper ADMM test factor by its positive integer denominator gives its numerator. -/
theorem upper_scaled : (upperDenominator : ℝ) * ADMM.RefinedEndpoint.upper =
    (upperNumerator : ℝ) := by
  rw [upper_quotient]
  have hq : (upperDenominator : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt upperDenominator_pos)
  field_simp

/-- The actual first normal at phase zero, multiplied by the positive test denominator. -/
def firstNormalNumerator : SparseVector :=
  [(1023, upperDenominator), (0, -upperDenominator),
    (1024, -upperDenominator), (2047, upperDenominator - upperNumerator)]

/-- The second support normal at phase zero, multiplied by the same positive test
denominator as the first normal. -/
def secondNormalNumerator : SparseVector :=
  [(1024, upperDenominator), (2047, upperNumerator - upperDenominator)]

/-- The first sparse comparison vector. Code zero compares to the origin, and nonzero codes
encode nonself phase comparisons. -/
def firstTarget (j : ℕ) : SparseVector :=
  if j = 0 then [(0, 1), (1024, 1), (2047, -1)]
  else [(0, 1), (1024, 1), (2047, -1),
    (j, -1), (1024 + j, -1), (1024 + (j - 1), 1)]

/-- The eta-only comparison vector, against the origin at code zero and against eta at
phase `j` otherwise. -/
def secondTarget (j : ℕ) : SparseVector :=
  if j = 0 then [(0, 1)] else [(0, 1), (j, -1)]

/-- The sparse difference of the scaled multiplier vertices at phases zero and 1023. -/
def residualVector : SparseVector := [(1024, 1), (2047, -1)]

/-- The integer interval numerator for the first support normal paired with its comparison
vector at code `j`. -/
def firstSupportNumerator (j : ℕ) : IntInterval :=
  pairNumerator firstNormalNumerator (firstTarget j)

/-- The integer interval numerator for the second support normal paired with its eta-only
comparison vector at code `j`. -/
def secondSupportNumerator (j : ℕ) : IntInterval :=
  pairNumerator secondNormalNumerator (secondTarget j)

/-- The integer interval numerator for the squared norm of the scaled multiplier difference. -/
def residualNormNumerator : IntInterval := pairNumerator residualVector residualVector

end ConsensusADMM.RefinedEndpoint.Certificate
