module

public import ReasLib.Probability.Convolution
public import Mathlib.Data.PNat.Defs
public import Mathlib.MeasureTheory.Group.Arithmetic

public section

open MeasureTheory

namespace MeasureTheory.ProbabilityMeasure

universe u

variable {E : Type u} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- A probability law on an additive measurable space is infinitely divisible if,
for every positive integer `n`, it admits an `n`th additive convolution root. -/
class IsInfinitelyDivisible (μ : ProbabilityMeasure E) : Prop where
  /-- For each positive integer `n`, there is a probability law whose `n`th convolution power is
  `μ`. -/
  exists_root : ∀ n : ℕ+, ∃ ν : ProbabilityMeasure E, ν ^ (n : ℕ) = μ

-- For `δ_x`, take the `n`th root `δ_(x / n)`.
/-- Every Dirac probability measure on `ℝ` is infinitely divisible. -/
instance diracProba_isInfinitelyDivisible (x : ℝ) :
    IsInfinitelyDivisible (diracProba x) where
  exists_root n := by
    refine ⟨diracProba (x / (n : ℝ)), ?_⟩
    have hn : (n : ℝ) ≠ 0 := by
      exact_mod_cast n.ne_zero
    rw [diracProba_pow_eq_nsmul, nsmul_eq_mul, mul_comm _ (x / (n : ℝ)), div_mul_cancel₀ _ hn]

end MeasureTheory.ProbabilityMeasure
