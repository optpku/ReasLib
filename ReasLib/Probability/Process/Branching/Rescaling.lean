module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

public section

open Filter MeasureTheory

noncomputable section

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At a positive scale `n`, the Galton–Watson population `Z` is sampled at generation
`⌊n * t⌋₊` and divided by `n`. At scale zero it is constant in time at the generation-zero
population. -/
@[expose] def rescaledGaltonWatsonProcess {Ω : Type*} (Z : ℕ → Ω → ℕ) (n : ℕ) :
    NNReal → Ω → NNReal :=
  if _ : n = 0 then
    fun _ ω ↦ Z 0 ω
  else
    fun t ω ↦ (Z (Nat.floor ((n : ℝ) * (t : ℝ))) ω : NNReal) / (n : NNReal)

/-- Every fixed-time coordinate of the rescaled Galton--Watson process
is measurable once the underlying discrete branching-process coordinates are measurable. -/
theorem measurable_rescaledGaltonWatsonProcess
    (Z : ℕ → Ω → ℕ) (hZ_meas : ∀ k : ℕ, Measurable (Z k))
    (n : ℕ) (t : NNReal) :
    Measurable (rescaledGaltonWatsonProcess Z n t) := by
  -- Proof comment: at fixed time `t`, the rescaled coordinate is either the zero-generation
  -- branch or the measurable discrete coordinate indexed by the deterministic floor time.
  by_cases hzero : n = 0
  · simpa [rescaledGaltonWatsonProcess, hzero] using
      (show Measurable (fun ω ↦ ((Z 0 ω : ℕ) : NNReal)) from by fun_prop)
  · simpa [rescaledGaltonWatsonProcess, hzero] using
      (show Measurable
          (fun ω ↦ ((Z (Nat.floor ((n : ℝ) * (t : ℝ))) ω : NNReal) / (n : NNReal))) from by
        fun_prop)

end ProbabilityTheory
