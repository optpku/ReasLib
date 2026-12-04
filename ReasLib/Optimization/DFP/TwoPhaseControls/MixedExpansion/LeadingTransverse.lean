/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedMap
public import ReasLib.Analysis.Asymptotics.UniformRemainder.Diagonal
public import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Leading transverse increment on the weighted mixed path

On the path with control `b = ε` and radius `r = ε ^ 2`, the recovered
shape and high-scale increments divided by `ε ^ 3` converge to
`((6 * J - P + 348) / 9, 8)` for fixed input coefficients `(P, J)`.
The uniform quadratic radius remainders control the error under this
substitution. The limiting affine map fixes `(198 / 5, 8)` and its
derivative has rows `(-1 / 9, 2 / 3)` and `(0, 0)`.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace DFP.TwoLeg.Mixed

/-- The shape and scale increments of the exact mixed two-leg map along
`b = ε`, `r = ε ^ 2`, with input coefficients `z = (P, J)`. -/
@[expose] def transverseIncrement (ε : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let y := map ε (input (ε, z.1, z.2) (ε ^ 2))
  (y.2.1 - 2, y.2.2 - 1)

/-- The exact weighted-path transverse increment evaluates by specializing the mixed map. -/
theorem transverseIncrement_apply (ε P J : ℝ) :
    transverseIncrement ε (P, J) =
      let y := map ε (input (ε, P, J) (ε ^ 2))
      (y.2.1 - 2, y.2.2 - 1) := by
  rfl

/-- The affine leading map on the transverse coefficients `(P, J)`. -/
@[expose] def leadingTransverse (z : ℝ × ℝ) : ℝ × ℝ :=
  ((6 * z.2 - z.1 + 348) / 9, 8)

/-- The affine leading transverse map sends `(P, J)` to
`((6 * J - P + 348) / 9, 8)`. -/
theorem leadingTransverse_apply (P J : ℝ) :
    leadingTransverse (P, J) = ((6 * J - P + 348) / 9, 8) := by
  rfl

/-- The derivative of the affine leading transverse map acts with matrix rows
`(-1 / 9, 2 / 3)` and `(0, 0)`. -/
theorem leadingTransverse_fderiv_apply (z v : ℝ × ℝ) :
    fderiv ℝ leadingTransverse z v =
      ((-(1 : ℝ) / 9) * v.1 + ((2 : ℝ) / 3) * v.2, 0) := by
  let L₁ : (ℝ × ℝ) →L[ℝ] ℝ :=
    ((-(1 : ℝ) / 9) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (((2 : ℝ) / 3) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := L₁.prod 0
  let c : ℝ × ℝ := ((348 : ℝ) / 9, 8)
  have hfun : leadingTransverse = fun w => L w + c := by
    funext w
    rcases w with ⟨P, J⟩
    rw [leadingTransverse_apply]
    simp [L, L₁, c]
    ring
  have hderiv : HasFDerivAt (fun w => L w + c) L z :=
    L.hasFDerivAt.add_const c
  rw [hfun, hderiv.fderiv]
  simp [L, L₁]

/-- The coefficient pair `(198 / 5, 8)` is fixed by the affine leading transverse map. -/
theorem leadingTransverse_fixedCoefficient :
    leadingTransverse ((198 / 5 : ℝ), 8) = ((198 / 5 : ℝ), 8) := by
  rw [leadingTransverse_apply]
  norm_num

/-- The error in the linear shape expansion of the mixed map. -/
def shapeRemainder (θ : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  let y := map θ.1 (input θ r)
  y.2.1 - 2 - (θ.1 * (6 * θ.2.2 - θ.2.1 + 348) / 9) * r

/-- The error in the linear high-scale expansion of the mixed map. -/
def scaleRemainder (θ : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  let y := map θ.1 (input θ r)
  y.2.2 - 1 - 8 * θ.1 * r

/-- Away from `ε = 0`, the normalized transverse error is exactly the pair of
normalized shape and scale remainders. -/
theorem normalized_transverseIncrement_sub_eq_remainders
    (ε P J : ℝ) (hε : ε ≠ 0) :
    (ε ^ 3)⁻¹ • transverseIncrement ε (P, J) - leadingTransverse (P, J) =
      ((ε ^ 3)⁻¹ • shapeRemainder (ε, P, J) (ε ^ 2),
        (ε ^ 3)⁻¹ • scaleRemainder (ε, P, J) (ε ^ 2)) := by
  rw [transverseIncrement_apply, leadingTransverse_apply]
  apply Prod.ext
  · simp [shapeRemainder]
    field_simp [hε]
  · simp [scaleRemainder]
    field_simp [hε]

/-- A fixed coefficient pair lies in the mixed parameter set for all sufficiently
small signed controls. -/
private theorem eventually_mem_parameterSet {β B P J : ℝ}
    (hβ : 0 < β) (hz : dist (P, J) (0, 0) ≤ B) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), (ε, P, J) ∈ parameterSet β B := by
  have habs_tendsto : Tendsto (fun ε : ℝ => |ε|) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ => |ε|) 0 :=
      continuous_abs.continuousAt
    simpa [ContinuousAt] using hcont
  have hsmall : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |ε| < β :=
    (habs_tendsto.eventually (Iio_mem_nhds hβ)).filter_mono inf_le_left
  filter_upwards [hsmall] with ε hε
  rw [mem_parameterSet]
  exact ⟨abs_le.mp hε.le, Metric.mem_closedBall.mpr hz⟩

/-- Uniform quadratic shape and scale expansions imply the normalized transverse
little-o estimate along `b = ε`, `r = ε²`. -/
theorem transverseIncrement_asymptotic_of_uniformRemainders
    {β B Cshape Cscale P J : ℝ}
    (hβ : 0 < β) (hz : dist (P, J) (0, 0) ≤ B)
    (hshape : Asymptotics.IsUniformRemainderOn
      shapeRemainder (parameterSet β B) Cshape 2)
    (hscale : Asymptotics.IsUniformRemainderOn
      scaleRemainder (parameterSet β B) Cscale 2) :
    (fun ε ↦
      (ε ^ 3)⁻¹ • transverseIncrement ε (P, J) - leadingTransverse (P, J))
      =o[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
  have hθ : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), (ε, P, J) ∈ parameterSet β B :=
    eventually_mem_parameterSet hβ hz
  have hshape_o :=
    Asymptotics.IsUniformRemainderOn.inv_cube_smul_comp_square_isLittleO_one
      (θ := fun ε ↦ (ε, P, J)) hshape hθ
  have hscale_o :=
    Asymptotics.IsUniformRemainderOn.inv_cube_smul_comp_square_isLittleO_one
      (θ := fun ε ↦ (ε, P, J)) hscale hθ
  have hpair := hshape_o.prod_left hscale_o
  have hfunctions :
      (fun ε : ℝ ↦
        ((ε ^ 3)⁻¹ • shapeRemainder (ε, P, J) (ε ^ 2),
          (ε ^ 3)⁻¹ • scaleRemainder (ε, P, J) (ε ^ 2))) =ᶠ[𝓝[≠] 0]
        (fun ε ↦
          (ε ^ 3)⁻¹ • transverseIncrement ε (P, J) - leadingTransverse (P, J)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεne : ε ≠ 0 := by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hε
    exact (normalized_transverseIncrement_sub_eq_remainders ε P J hεne).symm
  exact hpair.congr' hfunctions (Filter.EventuallyEq.rfl)

/-- After normalization by `ε ^ 3`, the exact transverse increment along
`b = ε` and `r = ε ^ 2` is asymptotic to the affine leading transverse map. -/
theorem transverseIncrement_asymptotic (P J : ℝ) :
    (fun ε ↦
      (ε ^ 3)⁻¹ • transverseIncrement ε (P, J) - leadingTransverse (P, J))
      =o[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
  let β : ℝ := 1 / 8
  let B : ℝ := dist (P, J) (0 : ℝ × ℝ)
  have hβ : 0 < β := by norm_num [β]
  have hβsmall : β < 1 / 4 := by norm_num [β]
  have hB : 0 ≤ B := dist_nonneg
  obtain ⟨Cshape, _, hshape⟩ := shapeExpansion β B hβ hβsmall hB
  obtain ⟨Cscale, _, hscale⟩ := scaleExpansion β B hβ hβsmall hB
  exact transverseIncrement_asymptotic_of_uniformRemainders hβ
    (show dist (P, J) (0, 0) ≤ B from le_rfl)
    (show Asymptotics.IsUniformRemainderOn shapeRemainder (parameterSet β B) Cshape 2 from hshape)
    (show Asymptotics.IsUniformRemainderOn scaleRemainder (parameterSet β B) Cscale 2 from hscale)

end DFP.TwoLeg.Mixed
