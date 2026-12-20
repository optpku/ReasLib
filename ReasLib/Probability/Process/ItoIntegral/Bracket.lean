/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Martingale.ContinuousSquareVariation
public import ReasLib.Probability.Process.PredictableSimple.L2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Itô integrands for an absolutely continuous bracket

A bracket witness for a continuous local martingale supplies a nonnegative
progressive density `a` whose time integral recovers the square variation.
Rescaling an integrand `H` by `sqrt a` converts the bracket-weighted square
`H² * a` to the ordinary square of the rescaled integrand. Its time-space `L²`
seminorm defines the finiteness, localization, and predictable simple
approximation conditions used for integration against the martingale.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

universe u

namespace ProbabilityTheory

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {ℱ : Filtration NNReal mΩ}

/-- An absolutely continuous square-variation witness for a continuous local martingale supplies
a continuous square-variation process and a nonnegative density. The real coercion of the
density is strongly progressive, and its integral on `[0, t]` recovers the supplied square
variation at every time and sample. -/
structure HasAbsolutelyContinuousSquareVariation
    (M : NNReal → Ω → ℝ) (hM : IsContinuousLocalMartingale ℱ μ M) where
  density : NNReal → Ω → NNReal
  squareVariation : NNReal → Ω → ℝ
  squareVariation_owner : IsContinuousSquareVariationProcess ℱ μ M squareVariation
  density_progMeasurable : MeasureTheory.IsStronglyProgressive ℱ fun t ω ↦ (density t ω : ℝ)
  squareVariation_eq :
    ∀ t : NNReal, ∀ ω : Ω,
      squareVariation t ω =
        ∫ s in Set.Icc (0 : ℝ) (t : ℝ), (density s.toNNReal ω : ℝ)

/-- The supplied nonnegative density in an absolutely continuous square-variation witness. -/
abbrev squareVariationDensity
    {M : NNReal → Ω → ℝ} {hM : IsContinuousLocalMartingale ℱ μ M}
    (hbr : HasAbsolutelyContinuousSquareVariation M hM) :
    NNReal → Ω → NNReal :=
  hbr.density

/-- The bracket-density integral `∫₀ᵗ H_s² d⟨M⟩_s`, written using the supplied density of `⟨M⟩`. -/
def bracketDensityIntegralUpTo
    {M : NNReal → Ω → ℝ} {hM : IsContinuousLocalMartingale ℱ μ M}
    (hbr : HasAbsolutelyContinuousSquareVariation M hM) (H : NNReal → Ω → ℝ) :
    NNReal → Ω → ℝ :=
  fun t ω ↦
    ∫ s in Set.Icc (0 : ℝ) (t : ℝ),
      (H s.toNNReal ω) ^ 2 * (squareVariationDensity hbr s.toNNReal ω : ℝ)

/-- The square-root coefficient `sqrt (d⟨M⟩ / dt)` used to rescale Itô integrands. -/
def squareVariationDensityRoot
    {M : NNReal → Ω → ℝ} {hM : IsContinuousLocalMartingale ℱ μ M}
    (hbr : HasAbsolutelyContinuousSquareVariation M hM) :
    NNReal → Ω → ℝ :=
  fun t ω ↦ Real.sqrt (squareVariationDensity hbr t ω : ℝ)

/-- The Brownian-side coefficient corresponding to the Itô integrand `H` against `M`. -/
def brownianRepresentationItoIntegrand
    {M : NNReal → Ω → ℝ} {hM : IsContinuousLocalMartingale ℱ μ M}
    (hbr : HasAbsolutelyContinuousSquareVariation M hM) (H : NNReal → Ω → ℝ) :
    NNReal → Ω → ℝ :=
  fun t ω ↦ H t ω * squareVariationDensityRoot hbr t ω

omit [IsProbabilityMeasure μ] in
/-- The pointwise square of the Brownian-rescaled integrand is the square of the original
integrand times the supplied square-variation density. -/
theorem HasAbsolutelyContinuousSquareVariation.weightedIntegrand_sq
    {M : NNReal → Ω → ℝ} {hM : IsContinuousLocalMartingale ℱ μ M}
    (hbr : HasAbsolutelyContinuousSquareVariation M hM) (H : NNReal → Ω → ℝ)
    (t : NNReal) (ω : Ω) :
    (brownianRepresentationItoIntegrand hbr H t ω) ^ 2 =
      (H t ω) ^ 2 * (squareVariationDensity hbr t ω : ℝ) := by
  rw [brownianRepresentationItoIntegrand, squareVariationDensityRoot, mul_pow,
    Real.sq_sqrt (NNReal.coe_nonneg (squareVariationDensity hbr t ω))]

/-- The extended `L²` seminorm `‖H‖_M` of the rescaled integrand on the time-space measure. -/
noncomputable def itoIntegrandNorm
    (M : NNReal → Ω → ℝ) {hM : IsContinuousLocalMartingale ℱ μ M}
    (hbr : HasAbsolutelyContinuousSquareVariation M hM) (H : NNReal → Ω → ℝ) : ℝ≥0∞ :=
  eLpNorm
    (MeasureTheory.processToTimeSpaceFun (brownianRepresentationItoIntegrand hbr H))
    2
    (MeasureTheory.processMeasure μ)

/-- The integrand `H` has finite extended seminorm `‖H‖_M`. -/
def HasFiniteItoIntegrandNorm
    (M : NNReal → Ω → ℝ) {hM : IsContinuousLocalMartingale ℱ μ M}
    (hbr : HasAbsolutelyContinuousSquareVariation M hM) (H : NNReal → Ω → ℝ) : Prop :=
  itoIntegrandNorm M hbr H < ∞

/-- The integrands `Hs n` converge to `H` if the seminorms `‖Hs n - H‖_M` tend to zero. -/
def TendstoInItoIntegrandNorm
    (M : NNReal → Ω → ℝ) {hM : IsContinuousLocalMartingale ℱ μ M}
    (hbr : HasAbsolutelyContinuousSquareVariation M hM)
    (Hs : ℕ → NNReal → Ω → ℝ) (H : NNReal → Ω → ℝ) : Prop :=
  Tendsto
    (fun n ↦ itoIntegrandNorm M hbr (fun t ω ↦ Hs n t ω - H t ω))
    atTop
    (𝓝 (0 : ℝ≥0∞))

/-- A localizing sequence for `∫ H dM` is a stopping-time approximation to `∞` along which the
truncated integrands have finite `M`-norm. -/
def IsItoLocalizingSequence
    (M : NNReal → Ω → ℝ) {hM : IsContinuousLocalMartingale ℱ μ M}
    (hbr : HasAbsolutelyContinuousSquareVariation M hM)
    (H : NNReal → Ω → ℝ) (τSeq : ℕ → Ω → NNReal) : Prop :=
  IsStoppingTimeApproximationUpTo ℱ μ
      (fun n ω ↦ (τSeq n ω : ENNReal)) (fun _ ↦ ∞) ∧
    ∀ n : ℕ,
      HasFiniteItoIntegrandNorm M hbr
        (processBeforeStoppingTime H fun ω ↦ (τSeq n ω : ENNReal))

/-- A family of predictable simple processes approximates `H` in `‖·‖_M` if every stage has
finite `M`-norm and the norms of the differences tend to `0`. -/
def IsPredictableSimpleItoApproximation
    (M : NNReal → Ω → ℝ) {hM : IsContinuousLocalMartingale ℱ μ M}
    (hbr : HasAbsolutelyContinuousSquareVariation M hM)
    (H : NNReal → Ω → ℝ) (Hs : ℕ → PredictableSimpleProcess ℱ) : Prop :=
  (∀ m : ℕ, HasFiniteItoIntegrandNorm M hbr (Hs m : NNReal → Ω → ℝ)) ∧
    TendstoInItoIntegrandNorm M hbr (fun m ↦ (Hs m : NNReal → Ω → ℝ)) H

end ProbabilityTheory
