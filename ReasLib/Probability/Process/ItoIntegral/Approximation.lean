/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.ItoIntegral.Bracket
public import ReasLib.Probability.Process.ItoIntegral.Dyadic
public import ReasLib.Probability.Process.Modification
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Approximation in measure for Itô integrals

For a continuous local martingale with absolutely continuous square
variation, the approximation specification uses predictable simple
integrands along a localizing sequence. At each fixed time it asks for
convergence in measure within each row and then convergence in measure of
the row limits. The module relates agreement with the dyadic realization
to indistinguishability and packages the approximation, local martingale,
and square-variation properties of a candidate integral.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 25.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

universe u

namespace ProbabilityTheory

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω}

variable {ℱ : Filtration NNReal mΩ}

/-- For every localizing sequence and every row-wise predictable simple approximation to the
integrand cut off at the corresponding stopping time, the dyadic Itô integral values at each
fixed time converge in measure along each row. The row limits on the same sample space converge
in measure to `N` at that time. -/
def HasApproximationFormula
    {M : NNReal → Ω → ℝ} (hM : IsContinuousLocalMartingale ℱ μ M)
    (hbr : HasAbsolutelyContinuousSquareVariation M hM)
    (H N : NNReal → Ω → ℝ) : Prop :=
  ∀ τSeq : ℕ → Ω → NNReal,
    IsItoLocalizingSequence M hbr H τSeq →
    ∀ Hs : ℕ → ℕ → PredictableSimpleProcess ℱ,
      ∀ _ :
        ∀ n : ℕ,
          IsPredictableSimpleItoApproximation M hbr
            (processBeforeStoppingTime H fun ω ↦ (τSeq n ω : ENNReal))
            (Hs n),
      ∀ t : NNReal,
        ∃ rowLimit : ℕ → Ω → ℝ,
          TendstoInMeasure μ rowLimit atTop (N t) ∧
            ∀ n : ℕ,
              TendstoInMeasure μ
                (fun m ω ↦
                  hM.dyadicItoIntegralProcess (Hs n m : NNReal → Ω → ℝ) t ω)
                atTop
                (rowLimit n)

/-- The process `N` agrees with the canonical dyadic pathwise Itô integral of `H` against `M`
outside one measurable null set, uniformly in time. -/
structure IsContinuousLocalMartingaleItoIntegralSourceOwner
    {M : NNReal → Ω → ℝ} {hM : IsContinuousLocalMartingale ℱ μ M}
    (H N : NNReal → Ω → ℝ) : Prop where
  indistinguishable_canonical :
    AreIndistinguishable μ N (hM.dyadicItoIntegralProcess H)

/-- A process satisfies the canonical dyadic Itô integral relation exactly when it is
indistinguishable from the dyadic integral process. -/
theorem IsContinuousLocalMartingaleItoIntegralSourceOwner.indistinguishable_canonical_iff
    {M : NNReal → Ω → ℝ} {hM : IsContinuousLocalMartingale ℱ μ M}
    {H N : NNReal → Ω → ℝ} :
    IsContinuousLocalMartingaleItoIntegralSourceOwner (hM := hM) H N ↔
      AreIndistinguishable μ N (hM.dyadicItoIntegralProcess H) :=
  ⟨fun h ↦ h.indistinguishable_canonical, fun h ↦ ⟨h⟩⟩

/-- The canonical dyadic Itô integral process satisfies the agreement relation with itself. -/
theorem IsContinuousLocalMartingaleItoIntegralSourceOwner.canonical
    {M H : NNReal → Ω → ℝ}
    (hM : IsContinuousLocalMartingale ℱ μ M) :
    IsContinuousLocalMartingaleItoIntegralSourceOwner (hM := hM) H
      (hM.dyadicItoIntegralProcess H) := by
  refine ⟨?_⟩
  refine ⟨∅, MeasurableSet.empty, by simp, ?_⟩
  intro t ω hω
  simp at hω

/-- For a continuous local martingale `M` with supplied absolutely continuous square variation,
the process `N` agrees with the canonical dyadic Itô integral of `H` against `M` at every
time outside one measurable null set. -/
structure IsContinuousLocalMartingaleItoIntegralSpec
    {M : NNReal → Ω → ℝ} {hM : IsContinuousLocalMartingale ℱ μ M}
    (hbr : HasAbsolutelyContinuousSquareVariation M hM)
    (H N : NNReal → Ω → ℝ) : Prop where
  /-- The process agrees with the canonical dyadic realization simultaneously at all times
  outside one measurable null set. -/
  itoIntegral : IsContinuousLocalMartingaleItoIntegralSourceOwner (hM := hM) H N

/-- Given a witness of absolutely continuous square variation for `M`, a process `N`
indistinguishable from the canonical dyadic Itô integral of `H` against `M` satisfies
the Itô integral agreement specification. -/
def IsContinuousLocalMartingaleItoIntegralSpec.ofIndistinguishable
    {M H N : NNReal → Ω → ℝ} {hM : IsContinuousLocalMartingale ℱ μ M}
    (hbr : HasAbsolutelyContinuousSquareVariation M hM)
    (h : AreIndistinguishable μ N (hM.dyadicItoIntegralProcess H)) :
    IsContinuousLocalMartingaleItoIntegralSpec (hM := hM) hbr H N :=
  ⟨(IsContinuousLocalMartingaleItoIntegralSourceOwner.indistinguishable_canonical_iff
    (hM := hM)).2 h⟩

/-- Given an absolutely continuous square-variation witness for `M`, the canonical dyadic
process for `H` satisfies the Itô integral specification of agreement with that realization. -/
theorem canonicalItoIntegralSpec
    {M H : NNReal → Ω → ℝ}
    (hM : IsContinuousLocalMartingale ℱ μ M)
    (hbr : HasAbsolutelyContinuousSquareVariation M hM) :
    IsContinuousLocalMartingaleItoIntegralSpec (hM := hM) hbr H
      (hM.dyadicItoIntegralProcess H) := by
  exact IsContinuousLocalMartingaleItoIntegralSpec.ofIndistinguishable hbr
    (IsContinuousLocalMartingaleItoIntegralSourceOwner.canonical
      (H := H) hM).indistinguishable_canonical

/-- For a continuous local martingale `M` with absolutely continuous square variation and a
progressively measurable `H` whose square times the square-variation density is almost surely
integrable on every finite horizon, there exists a process indistinguishable from the canonical
dyadic realization of `∫ H dM`. The canonical realization itself is such a process. -/
theorem exists_continuousLocalMartingaleItoIntegral
    {M H : NNReal → Ω → ℝ}
    (hM : IsContinuousLocalMartingale ℱ μ M)
    (hbr : HasAbsolutelyContinuousSquareVariation M hM)
    (hH_prog : MeasureTheory.IsStronglyProgressive ℱ H)
    (hH_sq :
      ∀ T : NNReal, ∀ᵐ ω ∂μ,
        IntegrableOn
          (fun s : ℝ ↦
            (H s.toNNReal ω) ^ 2 * (squareVariationDensity hbr s.toNNReal ω : ℝ))
          (Set.Icc (0 : ℝ) (T : ℝ))) :
    ∃ N : NNReal → Ω → ℝ,
      IsContinuousLocalMartingaleItoIntegralSpec (hM := hM) hbr H N := by
  let _ := hH_prog
  let _ := hH_sq
  let N : NNReal → Ω → ℝ := hM.dyadicItoIntegralProcess H
  refine ⟨N, ?_⟩
  -- Agreement with the canonical realization is witnessed by the canonical process itself.
  exact canonicalItoIntegralSpec (H := H) hM hbr

/-- An Itô integral specification for a continuous local martingale with absolutely continuous
square variation selects a process. It records indistinguishability from the canonical dyadic
realization, the double approximation in measure, the continuous local martingale property, and
the existence at each finite horizon of a continuous square-variation version whose stopped
process is indistinguishable from the stopped bracket-density integral. -/
structure ContinuousLocalMartingaleItoIntegralSpec
    {M : NNReal → Ω → ℝ} {hM : IsContinuousLocalMartingale ℱ μ M}
    (hbr : HasAbsolutelyContinuousSquareVariation M hM)
    (H : NNReal → Ω → ℝ) where
  process : NNReal → Ω → ℝ
  itoIntegral :
    IsContinuousLocalMartingaleItoIntegralSourceOwner (hM := hM) H process
  approximationFormula :
    HasApproximationFormula hM hbr H process
  continuousLocalMartingale :
    IsContinuousLocalMartingale ℱ μ process
  squareVariationUpTo :
    ∀ T : NNReal,
      ∃ squareVariationVersion : NNReal → Ω → ℝ,
        IsContinuousSquareVariationProcess ℱ μ process squareVariationVersion ∧
          AreIndistinguishable μ
            (stoppedProcess squareVariationVersion (fun _ ↦ (T : ENNReal)))
            (stoppedProcess (bracketDensityIntegralUpTo hbr H) (fun _ ↦ (T : ENNReal)))

/-- Assemble the Itô integral specification from a given process, its indistinguishability
from the dyadic realization, its double approximation in measure, its continuous local
martingale property, and its continuous square-variation formula on each finite horizon. -/
def ContinuousLocalMartingaleItoIntegralSpec.ofClauses
    {M : NNReal → Ω → ℝ} {hM : IsContinuousLocalMartingale ℱ μ M}
    {hbr : HasAbsolutelyContinuousSquareVariation M hM}
    {H : NNReal → Ω → ℝ}
    (N : NNReal → Ω → ℝ)
    (hIto : IsContinuousLocalMartingaleItoIntegralSourceOwner (hM := hM) H N)
    (hApprox : HasApproximationFormula hM hbr H N)
    (hLocal : IsContinuousLocalMartingale ℱ μ N)
    (hSquare :
      ∀ T : NNReal,
        ∃ squareVariationVersion : NNReal → Ω → ℝ,
          IsContinuousSquareVariationProcess ℱ μ N squareVariationVersion ∧
            AreIndistinguishable μ
              (stoppedProcess squareVariationVersion (fun _ ↦ (T : ENNReal)))
              (stoppedProcess (bracketDensityIntegralUpTo hbr H) (fun _ ↦ (T : ENNReal)))) :
    ContinuousLocalMartingaleItoIntegralSpec hbr H :=
  ⟨N, hIto, hApprox, hLocal, hSquare⟩

end ProbabilityTheory
