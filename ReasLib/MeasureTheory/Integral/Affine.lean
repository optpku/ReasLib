/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Algebra.ContinuousAffineMap

/-!
# Affine maps and integral averages

Composing an integrable real-valued function with a continuous affine self-map of
the reals preserves integrability under a finite measure. When the measure is
nonzero, averaging the composed function is the same as applying the affine map
to the original average.
-/

public section

open MeasureTheory Set

namespace ContinuousAffineMap

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- On a finite measure space, composing an integrable real-valued function with a
continuous affine self-map of `ℝ` preserves integrability. -/
lemma integrable_comp_real
    (g : ℝ →ᴬ[ℝ] ℝ) {x : Ω → ℝ} (hx : Integrable x μ) :
    Integrable (fun ω ↦ g (x ω)) μ := by
  -- Decompose the affine map into its linear part plus a constant, then use stability of
  -- integrability under linear composition and addition of a constant.
  have hdecomp : ∀ t : ℝ, g t = g.contLinear t + g 0 := by
    intro t
    simpa [Pi.add_apply, Function.const_apply] using congrFun (ContinuousAffineMap.decomp g) t
  have hlinear : Integrable (fun ω ↦ g.contLinear (x ω)) μ :=
    g.contLinear.integrable_comp hx
  have hconst : Integrable (fun _ : Ω ↦ g 0) μ :=
    integrable_const (g 0)
  refine (hlinear.add hconst).congr ?_
  filter_upwards with ω
  simpa using (hdecomp (x ω)).symm

/-- Under a finite nonzero measure, a continuous affine self-map of `ℝ` sends the average
of an integrable function to the average of its composition. -/
lemma average_comp_real [NeZero μ]
    (g : ℝ →ᴬ[ℝ] ℝ) {x : Ω → ℝ} (hx : Integrable x μ) :
    ⨍ ω, g (x ω) ∂μ = g (⨍ ω, x ω ∂μ) := by
  -- First handle the linear part of the affine map by commuting it with integration.
  have hlinear_average :
      ⨍ ω, g.contLinear (x ω) ∂μ = g.contLinear (⨍ ω, x ω ∂μ) := by
    calc
      ⨍ ω, g.contLinear (x ω) ∂μ
          = (μ.real univ)⁻¹ • ∫ ω, g.contLinear (x ω) ∂μ := by
              rw [MeasureTheory.average_eq]
      _ = (μ.real univ)⁻¹ • g.contLinear (∫ ω, x ω ∂μ) := by
            rw [ContinuousLinearMap.integral_comp_comm _ hx]
      _ = g.contLinear ((μ.real univ)⁻¹ • ∫ ω, x ω ∂μ) := by
            rw [← map_smul]
      _ = g.contLinear (⨍ ω, x ω ∂μ) := by
            rw [MeasureTheory.average_eq]
  have hdecomp : ∀ t : ℝ, g t = g.contLinear t + g 0 := by
    intro t
    simpa [Pi.add_apply, Function.const_apply] using congrFun (ContinuousAffineMap.decomp g) t
  -- Then rewrite both sides using the affine decomposition and the constant-average identity.
  calc
    ⨍ ω, g (x ω) ∂μ
        = ⨍ ω, (g.contLinear (x ω) + g 0) ∂μ := by
            apply MeasureTheory.average_congr
            filter_upwards with ω
            rw [hdecomp]
    _ = (μ.real univ)⁻¹ • ∫ ω, (g.contLinear (x ω) + g 0) ∂μ := by
          rw [MeasureTheory.average_eq]
    _ = (μ.real univ)⁻¹ •
          (∫ ω, g.contLinear (x ω) ∂μ + ∫ ω, g 0 ∂μ) := by
            rw [integral_add (g.contLinear.integrable_comp hx) (integrable_const (g 0))]
    _ = (μ.real univ)⁻¹ • ∫ ω, g.contLinear (x ω) ∂μ +
          (μ.real univ)⁻¹ • ∫ ω, g 0 ∂μ := by
            rw [smul_add]
    _ = ⨍ ω, g.contLinear (x ω) ∂μ + (μ.real univ)⁻¹ • ∫ ω, g 0 ∂μ := by
          rw [← MeasureTheory.average_eq]
    _ = g.contLinear (⨍ ω, x ω ∂μ) + (μ.real univ)⁻¹ • ∫ ω, g 0 ∂μ := by
          rw [hlinear_average]
    _ = g.contLinear (⨍ ω, x ω ∂μ) + g 0 := by
          rw [← MeasureTheory.average_eq, MeasureTheory.average_const]
    _ = g (⨍ ω, x ω ∂μ) := by
          exact (hdecomp _).symm

end ContinuousAffineMap
