/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/
module

public import ReasLib.Probability.Distributions.BetaGamma
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases

/-!
# The two-coordinate Dirichlet distribution

The two-coordinate Dirichlet measure is the pushforward of a product of
unit-rate gamma measures under normalization by the coordinate sum. For
positive shapes, projecting to the first coordinate gives a beta law with
the same pair of shapes. The projection result also applies to any random
vector with this Dirichlet law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 24.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The two-parameter Dirichlet law on pairs, obtained by normalizing two independent
unit-rate Gamma coordinates with shapes `θ₁` and `θ₂`. -/
@[expose] def dirichletPairMeasure (θ₁ θ₂ : ℝ) : Measure (Fin 2 → ℝ) :=
  (Measure.pi fun i : Fin 2 ↦ gammaMeasure (![θ₁, θ₂] i) 1).map
    (fun y i ↦ y i / ∑ j, y j)

-- Proof sketch: unfold `dirichletPairMeasure`; it is defined as the pushforward of the product
-- Gamma law under normalization by the total mass.
/-- Unfolding `dirichletPairMeasure θ₁ θ₂` gives the normalized-Gamma pushforward formula for the
two-parameter Dirichlet law. -/
theorem dirichletPairMeasure_def (θ₁ θ₂ : ℝ) :
    dirichletPairMeasure θ₁ θ₂ =
      (Measure.pi fun i : Fin 2 ↦ gammaMeasure (![θ₁, θ₂] i) 1).map
        (fun y i ↦ y i / ∑ j, y j) := by
  -- this theorem is just the defining equation of `dirichletPairMeasure`.
  rfl

/-- The Dirichlet pair law is the pushforward of the Gamma-product
pair law under the pairwise normalization map. -/
theorem dirichletPairMeasure_eq_map_gammaPairNormalize
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    dirichletPairMeasure θ₁ θ₂ =
      ((gammaMeasure θ₁ 1).prod (gammaMeasure θ₂ 1)).map
        (fun p : ℝ × ℝ ↦ ![p.1 / (p.1 + p.2), p.2 / (p.1 + p.2)]) := by
  have hnormalize :
      (fun y : Fin 2 → ℝ ↦ fun i ↦ y i / ∑ j, y j) =
        (fun y : Fin 2 → ℝ ↦ ![y 0 / (y 0 + y 1), y 1 / (y 0 + y 1)]) := by
    funext y
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two]
  have hbridge :
      (fun y : Fin 2 → ℝ ↦ ![y 0 / (y 0 + y 1), y 1 / (y 0 + y 1)]) =
        (fun p : ℝ × ℝ ↦ ![p.1 / (p.1 + p.2), p.2 / (p.1 + p.2)]) ∘
          MeasurableEquiv.finTwoArrow := by
    funext y
    simp [Function.comp]
  have hpairNormalize_meas :
      Measurable (fun p : ℝ × ℝ ↦
        (![(p.1 / (p.1 + p.2)), (p.2 / (p.1 + p.2))] : Fin 2 → ℝ)) := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · simpa using! measurable_fst.div (measurable_fst.add measurable_snd)
    · simpa using! measurable_snd.div (measurable_fst.add measurable_snd)
  have hpi :
      (Measure.pi fun i : Fin 2 ↦ gammaMeasure (![θ₁, θ₂] i) 1) =
        Measure.pi ![gammaMeasure θ₁ 1, gammaMeasure θ₂ 1] := by
    congr 1
    ext i
    fin_cases i <;> rfl
  have : IsProbabilityMeasure (gammaMeasure θ₁ 1) :=
    isProbabilityMeasure_gammaMeasure hθ₁ zero_lt_one
  have : IsProbabilityMeasure (gammaMeasure θ₂ 1) :=
    isProbabilityMeasure_gammaMeasure hθ₂ zero_lt_one
  -- rewrite the `Fin 2` Gamma product as an `ℝ × ℝ` product via
  -- `MeasurableEquiv.finTwoArrow`, then identify the normalization map on pairs.
  calc
    dirichletPairMeasure θ₁ θ₂
        = (Measure.pi ![gammaMeasure θ₁ 1, gammaMeasure θ₂ 1]).map
            (fun y : Fin 2 → ℝ ↦ fun i ↦ y i / ∑ j, y j) := by
          rw [dirichletPairMeasure_def, hpi]
    _ = (Measure.pi ![gammaMeasure θ₁ 1, gammaMeasure θ₂ 1]).map
          (fun y : Fin 2 → ℝ ↦ ![y 0 / (y 0 + y 1), y 1 / (y 0 + y 1)]) := by
          rw [Measure.map_congr (Filter.EventuallyEq.of_eq hnormalize)]
    _ = (Measure.pi ![gammaMeasure θ₁ 1, gammaMeasure θ₂ 1]).map
          ((fun p : ℝ × ℝ ↦ ![p.1 / (p.1 + p.2), p.2 / (p.1 + p.2)]) ∘
            MeasurableEquiv.finTwoArrow) := by
          rw [Measure.map_congr (Filter.EventuallyEq.of_eq hbridge)]
    _ = ((Measure.pi ![gammaMeasure θ₁ 1, gammaMeasure θ₂ 1]).map
          MeasurableEquiv.finTwoArrow).map
          (fun p : ℝ × ℝ ↦ ![p.1 / (p.1 + p.2), p.2 / (p.1 + p.2)]) := by
          rw [← Measure.map_map hpairNormalize_meas MeasurableEquiv.finTwoArrow.measurable]
    _ = ((gammaMeasure θ₁ 1).prod (gammaMeasure θ₂ 1)).map
          (fun p : ℝ × ℝ ↦ ![p.1 / (p.1 + p.2), p.2 / (p.1 + p.2)]) := by
          rw [(measurePreserving_finTwoArrow_vec (gammaMeasure θ₁ 1) (gammaMeasure θ₂ 1)).map_eq]

/-- The first Dirichlet coordinate has the `betaMeasure θ₁ θ₂`
law. -/
theorem map_apply_zero_dirichletPairMeasure_eq_beta
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    (dirichletPairMeasure θ₁ θ₂).map (fun z : Fin 2 → ℝ ↦ z 0) = betaMeasure θ₁ θ₂ := by
  let ratioSum : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 / (p.1 + p.2), p.1 + p.2)
  have : IsProbabilityMeasure (gammaMeasure (θ₁ + θ₂) 1) :=
    isProbabilityMeasure_gammaMeasure (add_pos hθ₁ hθ₂) zero_lt_one
  have hnormalize_meas :
      Measurable (fun p : ℝ × ℝ ↦
        (![(p.1 / (p.1 + p.2)), (p.2 / (p.1 + p.2))] : Fin 2 → ℝ)) := by
    -- the normalization map into `Fin 2 → ℝ` is coordinatewise measurable.
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · simpa using! measurable_fst.div (measurable_fst.add measurable_snd)
    · simpa using! measurable_snd.div (measurable_fst.add measurable_snd)
  have hratioSum_meas : Measurable ratioSum := by
    -- the scalar ratio and the total sum are both measurable.
    fun_prop
  have hcoord :
      (fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2)) = Prod.fst ∘ ratioSum := by
    -- the first normalized coordinate is the first projection after `ratioSum`.
    funext p
    rfl
  -- rewrite the Dirichlet pair as the normalized Gamma pair, convert the first
  -- coordinate into the first projection after `ratioSum`, and then project the Beta factor from
  -- the resulting product measure.
  calc
    (dirichletPairMeasure θ₁ θ₂).map (fun z : Fin 2 → ℝ ↦ z 0)
        = ((((gammaMeasure θ₁ 1).prod (gammaMeasure θ₂ 1)).map
            (fun p : ℝ × ℝ ↦ ![p.1 / (p.1 + p.2), p.2 / (p.1 + p.2)])).map
            fun z : Fin 2 → ℝ ↦ z 0) := by
          rw [dirichletPairMeasure_eq_map_gammaPairNormalize θ₁ θ₂ hθ₁ hθ₂]
    _ = ((gammaMeasure θ₁ 1).prod (gammaMeasure θ₂ 1)).map
          (fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2)) := by
          rw [Measure.map_map (measurable_pi_apply 0) hnormalize_meas]
          rfl
    _ = ((((gammaMeasure θ₁ 1).prod (gammaMeasure θ₂ 1)).map ratioSum).map Prod.fst) := by
          rw [hcoord, ← Measure.map_map measurable_fst hratioSum_meas]
    _ = (((betaMeasure θ₁ θ₂).prod (gammaMeasure (θ₁ + θ₂) 1)).map Prod.fst) := by
          rw [map_gammaPair_toRatioSum_eq_prod_beta_gamma θ₁ θ₂ hθ₁ hθ₂]
    _ = betaMeasure θ₁ θ₂ := by
          rw [(measurePreserving_fst
            (μ := betaMeasure θ₁ θ₂) (ν := gammaMeasure (θ₁ + θ₂) 1)).map_eq]

-- Proof sketch: realize the Dirichlet pair by normalized independent Gamma coordinates and
-- identify the first coordinate as the classical Beta-Gamma ratio with parameters `θ₁` and `θ₂`.
/-- If the pair `(X, 1 - X)` has the Dirichlet law with positive parameters
`θ₁, θ₂`, interpreted as `dirichletPairMeasure θ₁ θ₂`, then `X` has the Beta law with parameters
`θ₁, θ₂`. -/
theorem hasLaw_beta_of_hasLaw_dirichlet_pair
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hX : HasLaw (fun ω ↦ ![X ω, 1 - X ω]) (dirichletPairMeasure θ₁ θ₂) μ) :
    HasLaw X (betaMeasure θ₁ θ₂) μ := by
  have hcoord :
      HasLaw (fun z : Fin 2 → ℝ ↦ z 0) (betaMeasure θ₁ θ₂) (dirichletPairMeasure θ₁ θ₂) := by
    -- package the marginal identity of the first Dirichlet coordinate as a
    -- `HasLaw` statement so it can be composed with the given pair-valued law.
    refine
      { aemeasurable := (measurable_pi_apply 0).aemeasurable
        map_eq := map_apply_zero_dirichletPairMeasure_eq_beta θ₁ θ₂ hθ₁ hθ₂ }
  -- compose the coordinate law with the assumed law of `(X, 1 - X)`.
  simpa only using! (HasLaw.comp hcoord hX)

end ProbabilityTheory
