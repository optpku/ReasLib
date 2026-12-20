/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.IntersectionCut
public import ReasLib.Optimization.IntegerProgramming.LatticeTriangle

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ReasLib.Optimization.IntegerProgramming.SplitRay

/-!
# An intersection cut from the axis triangle

For the triangle with vertices `(0, 0)`, `(2, 0)`, and `(0, 2)`, each of the three
rays of the fixed corner tableau leaves the triangle at parameter `2` from the
apex `(1/2, 1/2)`. Taking reciprocals gives the cut with coefficient `1/2` on
each slack variable and right-hand side `1`. In the tableau coordinates this
is the inequality `y ≤ 0`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.2.
-/

open scoped Matrix

public section

namespace IntersectionCut.AxisTriangle

/-- The apex `(1/2, 1/2)` of the corner polyhedron tableau. -/
@[expose] noncomputable def apex : Fin 2 → ℝ :=
  ![(1 / 2 : ℝ), 1 / 2]

/-- The tableau apex has coordinates `(1/2, 1/2)`. -/
theorem apex_def :
    apex = ![(1 / 2 : ℝ), 1 / 2] :=
  rfl

/-- The three extreme rays of the corner polyhedron tableau, indexed in slack-coordinate order. -/
@[expose] noncomputable def rays : Fin 3 → Fin 2 → ℝ :=
  ![![(3 / 4 : ℝ), -(1 / 4 : ℝ)],
    ![-(1 / 4 : ℝ), (3 / 4 : ℝ)],
    ![-(1 / 4 : ℝ), -(1 / 4 : ℝ)]]

/-- The tableau rays in order are `(3/4, -1/4)`, `(-1/4, 3/4)`, and `(-1/4, -1/4)`. -/
theorem rays_def :
    rays =
      ![![(3 / 4 : ℝ), -(1 / 4 : ℝ)],
        ![-(1 / 4 : ℝ), (3 / 4 : ℝ)],
        ![-(1 / 4 : ℝ), -(1 / 4 : ℝ)]] :=
  rfl

/-- The normalized intersection-cut coefficient vector `(1/2, 1/2, 1/2)`. -/
@[expose] noncomputable def cutCoeffs : Fin 3 → ℝ :=
  ![(1 / 2 : ℝ), 1 / 2, 1 / 2]

/-- Each of the three normalized intersection-cut coefficients is `1/2`. -/
theorem cutCoeffs_def :
    cutCoeffs = ![(1 / 2 : ℝ), 1 / 2, 1 / 2] :=
  rfl

/-- The intersection-cut halfspace in the slack variables `s₁`, `s₂`, and `s₃`. -/
@[expose] def slackCut : Set (Fin 3 → ℝ) :=
  {s : Fin 3 → ℝ | 1 ≤ (1 / 2 : ℝ) * s 0 + (1 / 2 : ℝ) * s 1 + (1 / 2 : ℝ) * s 2}

/-- Membership in the slack halfspace is exactly the inequality
`(1/2) s₁ + (1/2) s₂ + (1/2) s₃ ≥ 1`. -/
theorem mem_slackCut_iff
    {s : Fin 3 → ℝ} :
    s ∈ slackCut ↔
      1 ≤ (1 / 2 : ℝ) * s 0 + (1 / 2 : ℝ) * s 1 + (1 / 2 : ℝ) * s 2 :=
  Iff.rfl

/-- The tableau expression for the continuous basic variable `y` in the three slack variables. -/
@[expose] noncomputable def tableauY (s : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) - (1 / 4 : ℝ) * s 0 - (1 / 4 : ℝ) * s 1 - (1 / 4 : ℝ) * s 2

/-- The tableau coordinate `y` is the affine form `1/2 - (1/4) s₁ - (1/4) s₂ - (1/4) s₃`. -/
theorem tableauY_apply
    (s : Fin 3 → ℝ) :
    tableauY s =
      (1 / 2 : ℝ) - (1 / 4 : ℝ) * s 0 - (1 / 4 : ℝ) * s 1 - (1 / 4 : ℝ) * s 2 :=
  rfl

/-- Along each tableau ray, the nonnegative parameters for staying inside the axis triangle
form the closed interval `[0, 2]`. -/
lemma rayAdmissibleParameters_eq_Icc
    (j : Fin 3) :
    IntersectionCut.ray_admissible_parameters
        ReasLib.Optimization.IntegerProgramming.LatticeTriangle.axisTriangle
        apex
        rays
        j = Set.Icc (0 : ℝ) 2 := by
  -- Each ray reduces the three facet inequalities to bounds on its parameter.
  fin_cases j <;>
    ext t <;>
    rw [IntersectionCut.mem_ray_admissible_parameters_iff, Set.mem_Icc,
      ReasLib.Optimization.IntegerProgramming.LatticeTriangle.axisTriangle_eq_halfspaces, apex_def, rays_def]
  · constructor
    · intro ht
      rcases ht with ⟨ht0, htmem⟩
      have htmem' :
          0 ≤ (1 / 2 : ℝ) + t * (3 / 4 : ℝ) ∧
            0 ≤ (1 / 2 : ℝ) + t * (-(1 / 4 : ℝ)) ∧
            ((1 / 2 : ℝ) + t * (3 / 4 : ℝ)) + ((1 / 2 : ℝ) + t * (-(1 / 4 : ℝ))) ≤ 2 := by
        simpa using htmem
      refine ⟨ht0, ?_⟩
      linarith [htmem'.2.1]
    · rintro ⟨ht0, ht2⟩
      refine ⟨ht0, ?_⟩
      simp
      constructor
      · linarith
      constructor
      · linarith
      · linarith
  · constructor
    · intro ht
      rcases ht with ⟨ht0, htmem⟩
      have htmem' :
          0 ≤ (1 / 2 : ℝ) + t * (-(1 / 4 : ℝ)) ∧
            0 ≤ (1 / 2 : ℝ) + t * (3 / 4 : ℝ) ∧
            ((1 / 2 : ℝ) + t * (-(1 / 4 : ℝ))) + ((1 / 2 : ℝ) + t * (3 / 4 : ℝ)) ≤ 2 := by
        simpa using htmem
      refine ⟨ht0, ?_⟩
      linarith [htmem'.1]
    · rintro ⟨ht0, ht2⟩
      refine ⟨ht0, ?_⟩
      simp
      constructor
      · linarith
      constructor
      · linarith
      · linarith
  · constructor
    · intro ht
      rcases ht with ⟨ht0, htmem⟩
      have htmem' :
          0 ≤ (1 / 2 : ℝ) + t * (-(1 / 4 : ℝ)) ∧
            0 ≤ (1 / 2 : ℝ) + t * (-(1 / 4 : ℝ)) ∧
            ((1 / 2 : ℝ) + t * (-(1 / 4 : ℝ))) + ((1 / 2 : ℝ) + t * (-(1 / 4 : ℝ))) ≤ 2 := by
        simpa using htmem
      refine ⟨ht0, ?_⟩
      linarith [htmem'.1]
    · rintro ⟨ht0, ht2⟩
      refine ⟨ht0, ?_⟩
      simp
      constructor
      · linarith
      · linarith

/-- The real exit parameter of each tableau ray from the axis triangle is `2`. -/
lemma rayParameter_toReal_eq_two
    (j : Fin 3) :
    (IntersectionCut.ray_intersection_parameter
        ReasLib.Optimization.IntegerProgramming.LatticeTriangle.axisTriangle
        apex
        rays
        j).toReal = 2 := by
  have hparam :
      IntersectionCut.ray_intersection_parameter
          ReasLib.Optimization.IntegerProgramming.LatticeTriangle.axisTriangle
          apex
          rays
          j =
        ENNReal.ofReal 2 := by
    rw [IntersectionCut.ray_intersection_parameter_def,
      rayAdmissibleParameters_eq_Icc j]
    simpa using ENNReal.sSup_ofReal_image_Icc_zero (c := 2) (by norm_num)
  -- After the admissible-parameter set is identified, the ENNReal-to-real conversion is
  -- immediate.
  calc
    (IntersectionCut.ray_intersection_parameter
        ReasLib.Optimization.IntegerProgramming.LatticeTriangle.axisTriangle
        apex
        rays
        j).toReal = (ENNReal.ofReal 2).toReal := by rw [hparam]
    _ = 2 := by simp

/-- The intersection cut `(1/2) s₁ + (1/2) s₂ + (1/2) s₃ ≥ 1` is equivalent under the
tableau equation `y = 1/2 - (1/4) s₁ - (1/4) s₂ - (1/4) s₃` to `y ≤ 0`. -/
theorem mem_slackCut_iff_tableauY_nonpositive
    (s : Fin 3 → ℝ) :
    s ∈ slackCut ↔ tableauY s ≤ 0 := by
  rw [mem_slackCut_iff, tableauY_apply]
  constructor <;> intro h <;> linarith

/-- The axis triangle with vertices `(0, 0)`, `(2, 0)`, and `(0, 2)` yields the intersection-cut
coefficient vector `(1/2, 1/2, 1/2)` for the fixed corner tableau. -/
theorem intersectionCutCoeffs_eq :
    IntersectionCut.intersection_cut_coeff
        ReasLib.Optimization.IntegerProgramming.LatticeTriangle.axisTriangle
        apex
        rays =
      cutCoeffs := by
  -- Compute each coefficient as the reciprocal of the corresponding ray-intersection parameter.
  ext j
  fin_cases j <;>
    rw [IntersectionCut.intersection_cut_coeff_eq_inv_ray_intersection_parameter,
      cutCoeffs_def,
      rayParameter_toReal_eq_two] <;>
    norm_num

end IntersectionCut.AxisTriangle
