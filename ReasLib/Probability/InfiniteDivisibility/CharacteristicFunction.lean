module

public import ReasLib.Probability.InfiniteDivisibility
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

public section

open scoped MeasureTheory
open MeasureTheory

/-- A complex-valued function on `ℝ` is a characteristic function of a probability law when it is
the Fourier transform of some probability measure on `ℝ`. -/
@[expose] def IsCFP (φ : ℝ → ℂ) : Prop :=
  ∃ μ : ProbabilityMeasure ℝ, charFun μ = φ

/-- A function on `ℝ` is infinitely divisible in the characteristic-function sense if, for each
positive integer `n`, it is the pointwise `n`th power of the characteristic function of a
probability law on `ℝ`. -/
@[expose] def IsInfinitelyDivisibleCFP (φ : ℝ → ℂ) : Prop :=
  ∀ n : ℕ+, ∃ φn : ℝ → ℂ,
    IsCFP φn ∧ φ = fun t ↦ φn t ^ (n : ℕ)

namespace MeasureTheory.ProbabilityMeasure

/-- The characteristic function of a probability law on `ℝ` realizes the predicate `IsCFP`. -/
theorem isCFP_charFun (μ : ProbabilityMeasure ℝ) :
    IsCFP (charFun μ) :=
  ⟨μ, rfl⟩

/-- The characteristic function of the `n`th convolution power is the pointwise `n`th power of the
underlying characteristic function. -/
theorem charFun_pow (μ : ProbabilityMeasure ℝ) (n : ℕ) :
    charFun ((μ ^ n : ProbabilityMeasure ℝ) : Measure ℝ) = fun t ↦ charFun μ t ^ n := by
  induction n with
  | zero =>
      -- The zeroth convolution power is `δ₀`, whose characteristic function is `1`.
      funext t
      simp [one_eq_diracProba, diracProba]
  | succ n ih =>
      -- Convolution by one more factor multiplies by its characteristic function.
      funext t
      simp only [pow_succ, toMeasure_mul, charFun_conv, congrFun ih t]

-- Proof sketch: choose an `n`th convolution root from `exists_root`, then identify the
-- characteristic function of its convolution power with the `n`th pointwise power of the root
-- characteristic function using `charFun_pow`.
/-- The characteristic function of an infinitely divisible probability law is infinitely divisible
in the characteristic-function sense. -/
theorem charFun_isInfinitelyDivisible {μ : ProbabilityMeasure ℝ} (hμ : IsInfinitelyDivisible μ) :
    IsInfinitelyDivisibleCFP (charFun μ) := by
  intro n
  rcases hμ.exists_root n with ⟨ν, hν⟩
  refine ⟨charFun ν, isCFP_charFun ν, ?_⟩
  -- Proof comment: pass the chosen convolution root through `charFun_pow`.
  calc
    charFun μ = charFun ((ν ^ (n : ℕ) : ProbabilityMeasure ℝ) : Measure ℝ) := by rw [hν]
    _ = fun t ↦ charFun ν t ^ (n : ℕ) := charFun_pow ν (n : ℕ)

end MeasureTheory.ProbabilityMeasure
