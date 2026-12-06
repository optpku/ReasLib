/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.SpecialFunctions.KernelMoment
public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerLaw

/-!
# Quadrature and power-law profile identities

The finite kernel quadrature is a prefix of the successor-indexed weighted series.
The power-law identities describe the rescaled step and positive modes and factor the
Tikhonov denominator.
-/

open scoped BigOperators

/- vogel | Chap07.Theorem_7_27 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_27.Profile
The quadrature sum shifts the positive indices in `Finset.Icc 1 n` to the zero-based
`Finset.range n`, evaluating the kernel at each successor times the step.
-/
#check (_root_.KernelMoment.quadratureSum_eq_sumRangeSeries :
  ∀ (p : ℝ) (j : ℕ) (s : ℝ) (n : ℕ) (h : ℝ),
    KernelMoment.quadratureSum p j s n h =
      ∑ k ∈ Finset.range n, h * KernelMoment.integrand p j s (((k + 1 : ℕ) : ℝ) * h))

/- Raising the rescaled step to the real power `p` recovers the ratio `α / c`. -/
#check (_root_.Tikhonov.rescaledStep_rpow :
  ∀ {α c p : ℝ}, 0 < α → 0 < c → 1 < p →
    (((α / c) ^ (1 / p)) ^ p) = α / c)

/- The `p`-th real power of the rescaled positive mode is the mode raised to `p`
times the ratio `α / c`. -/
#check (_root_.Tikhonov.rescaledMode_rpow :
  ∀ {α c p : ℝ}, 0 < α → 0 < c → 1 < p → ∀ (i : ℕ+),
    (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p) = (i : ℝ) ^ p * (α / c))

/- The Tikhonov denominator factors as `c i^{-p}` times one plus the `p`-th
real power of the rescaled mode. -/
#check (_root_.Tikhonov.powerLawDenominator_eq_rescaled :
  ∀ {α c p : ℝ}, 0 < α → 0 < c → 1 < p → ∀ (i : ℕ+),
    α + c * (i : ℝ) ^ (-p) =
      c * (i : ℝ) ^ (-p) * (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)))
