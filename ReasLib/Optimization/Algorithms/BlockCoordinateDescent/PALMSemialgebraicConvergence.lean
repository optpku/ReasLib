/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.BlockCoordinateDescent.PALMConvergence
public import ReasLib.Optimization.Problems.TwoBlockObjective.Semialgebraic

/-!
# Convergence of semialgebraic PALM runs

Semialgebraicity of the finite graphs of the two block costs and the
coupling gives the Kurdyka–Łojasiewicz property for the composite objective.
For a bounded PALM run under the stated lower-boundedness, smoothness and
step assumptions, this yields convergence of the full sequence to a
limiting critical point on the Hilbert product.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace PALM

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
  {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {L₁ : EuclideanSpace ℝ (Fin m) → NNReal} {L₂ : EuclideanSpace ℝ (Fin n) → NNReal}
  {γ₁ γ₂ : ℝ} {s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  {z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
  (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g) (hH : ContDiff ℝ 1 H)
  (hObjectiveBelow : BddBelow (Set.range (objective f g H)))
  (hfBelow : BddBelow (Set.range f)) (hgBelow : BddBelow (Set.range g))
  (hSliceX : ReasLib.SliceHasLipschitzGradient (fun y x ↦ H (x, y)) L₁)
  (hSliceY : ReasLib.SliceHasLipschitzGradient (fun x y ↦ H (x, y)) L₂)
  (hModuliX : NNReal.HasPositiveIntervalBounds (fun k ↦ L₁ (z k).2))
  (hModuliY : NNReal.HasPositiveIntervalBounds (fun k ↦ L₂ (z k).1))
  (hJoint : ReasLib.HasLipschitzGradientOnBounded
    (fun point : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      H point.ofLp))
  (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
  (hRun : IsRun f g H L₁ L₂ γ₁ γ₂ s₀ z)

variable (hfSemialgebraic : Function.isSemialgebraic (f ∘ WithLp.toLp 2))
  (hgSemialgebraic : Function.isSemialgebraic (g ∘ WithLp.toLp 2))
  (hHSemialgebraic : Function.isSemialgebraic (fun coords : Sum (Fin n) (Fin m) → ℝ ↦
    (H (WithLp.toLp 2 (coords ∘ Sum.inl), WithLp.toLp 2 (coords ∘ Sum.inr)) : WithTop ℝ)))
  (hBounded : Bornology.IsBounded (Set.range z))

include hfProper hfLsc hgProper hgLsc hH hfSemialgebraic hgSemialgebraic hHSemialgebraic

include hObjectiveBelow hfBelow hgBelow hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂
  hRun hBounded in
/-- A bounded PALM run with proper lower semicontinuous block terms, a C¹ coupling,
and the stated descent hypotheses converges to a limiting critical point when the
finite graphs of `f`, `g`, and `H` are semialgebraic. -/
theorem tendsto_critical_of_semialgebraic :
    ∃ limit, Filter.Tendsto z Filter.atTop (𝓝 limit) ∧
      WithLp.toLp 2 limit ∈
        Subdifferential.criticalSet (WithBot.some ∘ objective f g H ∘ WithLp.ofLp) := by
  -- The semialgebraic KL theorem supplies the only extra convergence hypothesis.
  exact PALM.tendsto_critical hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow hgBelow
    hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hBounded
    (PALM.isKL_of_semialgebraic f g H hfProper hfLsc hgProper hgLsc hH
      hfSemialgebraic hgSemialgebraic hHSemialgebraic)

end PALM
