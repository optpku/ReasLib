/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.TangentCone
public import ReasLib.Optimization.Optimality.KKT.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Existence of KKT multipliers under linear independence

For finitely many differentiable inequality constraints in a real Hilbert space,
a feasible local minimizer admits a Karush–Kuhn–Tucker multiplier when the active
constraint gradients are linearly independent. The objective gradient is a
nonnegative linear combination of the active gradients. Extending these coefficients
by zero on inactive constraints gives stationarity and complementary slackness.
-/

public section

noncomputable section

universe u v

open scoped BigOperators Classical

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type v} [Fintype ι]

namespace KKT

/-- The local minimum annihilates the orthogonal complement of the active
span, so the objective gradient lies in the active span. -/
private lemma exists_activeStationarity
    (J : H → ℝ) (c : ι → H → ℝ) (fStar : H)
    (hfStar : ∀ i, 0 ≤ c i fStar)
    (hmin : IsLocalMinOn J {f | ∀ i, 0 ≤ c i f} fStar)
    (hJ : DifferentiableAt ℝ J fStar)
    (hc : ∀ i, DifferentiableAt ℝ (c i) fStar)
    (hregular : ConstraintQualification.IsRegularPoint c fStar) :
    ∃ lambdaA : ActiveSet.Index c fStar → ℝ,
      gradient J fStar = ∑ i, lambdaA i • gradient (c i.1) fStar := by
  let S : Submodule ℝ H := ActiveSet.gradientSpan c fStar
  have hGradient_mem : gradient J fStar ∈ S := by
    have hGradient_mem_orthogonal : gradient J fStar ∈ Sᗮᗮ := by
      -- Every vector orthogonal to the active span gives a zero directional derivative at the
      -- local minimizer, so the objective gradient annihilates `Sᗮ`.
      refine (Sᗮ.mem_orthogonal (gradient J fStar)).2 ?_
      intro y hyS
      have hy_active_eq_zero :
          ∀ i : ActiveSet.Index c fStar, inner ℝ (gradient (c i.1) fStar) y = 0 := by
        intro i
        have hi_mem : gradient (c i.1) fStar ∈ S := by
          exact Submodule.subset_span ⟨i, rfl⟩
        exact (S.mem_orthogonal y).1 hyS _ hi_mem
      have hy_tangent :
          y ∈ posTangentConeAt {f | ∀ i, 0 ≤ c i f} fStar := by
        -- Orthogonality to every active gradient gives the nonnegative first-order inequalities.
        refine ConstraintQualification.linearizedFeasibleDirection_mem_posTangentCone c fStar hfStar hc hregular ?_
        intro i
        exact le_of_eq (hy_active_eq_zero i).symm
      have hnegy_tangent :
          -y ∈ posTangentConeAt {f | ∀ i, 0 ≤ c i f} fStar := by
        -- The same orthogonality identity applies to `-y`.
        refine ConstraintQualification.linearizedFeasibleDirection_mem_posTangentCone c fStar hfStar hc hregular ?_
        intro i
        have hi_zero := hy_active_eq_zero i
        exact le_of_eq (by simpa [hi_zero])
      have hderiv_zero :
          (fderiv ℝ J fStar) y = 0 :=
        hmin.hasFDerivWithinAt_eq_zero hJ.hasFDerivAt.hasFDerivWithinAt hy_tangent hnegy_tangent
      -- Rewriting the Fréchet derivative through the gradient gives the orthogonality relation.
      rw [hJ.hasGradientAt.fderiv_apply] at hderiv_zero
      simpa [inner_eq_zero_symm] using hderiv_zero
    have hclosure : S.topologicalClosure = S :=
      S.closed_of_finiteDimensional.submodule_topologicalClosure_eq
    -- Finite dimensionality makes the double orthogonal complement collapse back to `S`.
    rw [Submodule.orthogonal_orthogonal_eq_closure, hclosure] at hGradient_mem_orthogonal
    exact hGradient_mem_orthogonal
  obtain ⟨lambdaA, hspan⟩ :=
    (ActiveSet.mem_gradientSpan_iff_exists_coefficients c fStar).1 hGradient_mem
  -- Reading span membership as a coefficient identity yields the active stationarity formula.
  exact ⟨lambdaA, hspan.symm⟩

/-- The active stationarity coefficients are nonnegative because each
active right-inverse direction is first-order feasible. -/
private lemma activeMultipliers_nonneg
    (J : H → ℝ) (c : ι → H → ℝ) (fStar : H)
    (hfStar : ∀ i, 0 ≤ c i fStar)
    (hmin : IsLocalMinOn J {f | ∀ i, 0 ≤ c i f} fStar)
    (hJ : DifferentiableAt ℝ J fStar)
    (hc : ∀ i, DifferentiableAt ℝ (c i) fStar)
    (hregular : ConstraintQualification.IsRegularPoint c fStar)
    {lambdaA : ActiveSet.Index c fStar → ℝ}
    (hStationarity :
      gradient J fStar = ∑ i, lambdaA i • gradient (c i.1) fStar) :
    ∀ i : ActiveSet.Index c fStar, 0 ≤ lambdaA i := by
  classical
  obtain ⟨w, hw_self, hw_ne⟩ := ConstraintQualification.exists_activeRightInverseFamily c fStar hregular
  intro i
  have hw_tangent : (w i : H) ∈ posTangentConeAt {f | ∀ i, 0 ≤ c i f} fStar := by
    -- The right-inverse direction has nonnegative active derivatives by construction.
    refine ConstraintQualification.linearizedFeasibleDirection_mem_posTangentCone c fStar hfStar hc hregular ?_
    intro j
    by_cases hji : j = i
    · rw [hji, hw_self i]
      positivity
    · rw [hw_ne i j hji]
  have hderiv_nonneg :
      0 ≤ inner ℝ (gradient J fStar) (w i : H) := by
    have hnonneg :=
      hmin.hasFDerivWithinAt_nonneg hJ.hasFDerivAt.hasFDerivWithinAt hw_tangent
    -- Rewrite the objective derivative through the gradient.
    rw [hJ.hasGradientAt.fderiv_apply] at hnonneg
    simpa using hnonneg
  have hpairing :
      inner ℝ (gradient J fStar) (w i : H) = lambdaA i := by
    -- The active right-inverse family extracts the `i`-th coefficient from stationarity.
    rw [hStationarity, sum_inner, Finset.sum_eq_single_of_mem i (by simp)]
    · rw [real_inner_smul_left, hw_self i, mul_one]
    · intro j _ hji
      rw [real_inner_smul_left, hw_ne i j hji, mul_zero]
  simpa [hpairing] using hderiv_nonneg

/-- Once the active-set multipliers satisfy stationarity and
nonnegativity on `ActiveSet.Index c fStar`, extending them by zero on inactive constraints
produces a global KKT multiplier. -/
lemma extendActiveMultipliers_isMultiplier
    (J : H → ℝ) (c : ι → H → ℝ) (fStar : H)
    (hfStar : ∀ i, 0 ≤ c i fStar)
    (lambdaA : ActiveSet.Index c fStar → ℝ)
    (hStationarity :
      gradient J fStar = ∑ i : ActiveSet.Index c fStar, lambdaA i • gradient (c i.1) fStar)
    (hDualNonneg : ∀ i : ActiveSet.Index c fStar, 0 ≤ lambdaA i) :
    ∃ μ : ι → ℝ, IsMultiplier J c fStar μ := by
  classical
  let μ : ι → ℝ := fun i ↦ if h : c i fStar = 0 then lambdaA ⟨i, h⟩ else 0
  refine ⟨μ, ?_⟩
  refine ofConditions ?_ ?_ hfStar ?_
  · -- Reindex the global sum by the active-set subtype because `μ` vanishes off that set.
    have hsum :
        ∑ i, μ i • gradient (c i) fStar =
          ∑ i : ActiveSet.Index c fStar, lambdaA i • gradient (c i.1) fStar := by
      refine Finset.sum_congr_set (ActiveSet.active c fStar)
        (fun i ↦ μ i • gradient (c i) fStar)
        (fun i : ActiveSet.Index c fStar ↦ lambdaA i • gradient (c i.1) fStar)
        ?_ ?_
      · intro i hi
        have hzero := (ActiveSet.mem_active c fStar i).mp hi
        simp [μ, hzero]
      · intro i hi
        have hnot : c i fStar ≠ 0 := fun hzero ↦ hi ((ActiveSet.mem_active c fStar i).mpr hzero)
        simp [μ, hnot]
    -- The active-index stationarity identity is exactly the full stationarity sum for `μ`.
    calc
      gradient J fStar = ∑ i : ActiveSet.Index c fStar, lambdaA i • gradient (c i.1) fStar :=
        hStationarity
      _ = ∑ i, μ i • gradient (c i) fStar := hsum.symm
  · intro i
    -- Active coefficients inherit nonnegativity, and inactive coefficients are defined to be zero.
    by_cases hi : c i fStar = 0
    · simpa [μ, hi] using hDualNonneg ⟨i, hi⟩
    · simp [μ, hi]
  · intro i
    -- Complementarity is immediate from the zero extension on inactive indices.
    by_cases hi : c i fStar = 0
    · simp [μ, hi]
    · simp [μ, hi]

/-- At a feasible local minimum of `J` with differentiable objective and constraints and with
LICQ, the objective gradient is a nonnegative linear combination of the active gradients. -/
private lemma exists_activeMultipliersData
    (J : H → ℝ) (c : ι → H → ℝ) (fStar : H)
    (hfStar : ∀ i, 0 ≤ c i fStar)
    (hmin : IsLocalMinOn J {f | ∀ i, 0 ≤ c i f} fStar)
    (hJ : DifferentiableAt ℝ J fStar)
    (hc : ∀ i, DifferentiableAt ℝ (c i) fStar)
    (hregular : ConstraintQualification.IsRegularPoint c fStar) :
    ∃ lambdaA : ActiveSet.Index c fStar → ℝ,
      gradient J fStar = ∑ i : ActiveSet.Index c fStar, lambdaA i • gradient (c i.1) fStar ∧
      (∀ i : ActiveSet.Index c fStar, 0 ≤ lambdaA i) := by
  obtain ⟨lambdaA, hStationarity⟩ :=
    exists_activeStationarity J c fStar hfStar hmin hJ hc hregular
  refine ⟨lambdaA, hStationarity, ?_⟩
  -- Reuse the active right-inverse directions to upgrade stationarity to dual feasibility.
  exact activeMultipliers_nonneg J c fStar hfStar hmin hJ hc hregular hStationarity

/-- A feasible local minimizer `fStar` of a differentiable objective `J` subject to finitely
many differentiable constraints `0 ≤ c i` admits a Karush–Kuhn–Tucker multiplier if the active
constraint gradients are linearly independent at `fStar`. Differentiability is required at
`fStar`. -/
theorem exists_isMultiplier (J : H → ℝ) (c : ι → H → ℝ) (fStar : H)
    (hfStar : ∀ i, 0 ≤ c i fStar)
    (hmin : IsLocalMinOn J {f | ∀ i, 0 ≤ c i f} fStar)
    (hJ : DifferentiableAt ℝ J fStar)
    (hc : ∀ i, DifferentiableAt ℝ (c i) fStar)
    (hregular : ConstraintQualification.IsRegularPoint c fStar) :
    ∃ μ : ι → ℝ, IsMultiplier J c fStar μ := by
  -- First construct multipliers on the active constraints only.
  obtain ⟨lambdaA, hStationarity, hDualNonneg⟩ :=
    exists_activeMultipliersData J c fStar hfStar hmin hJ hc hregular
  -- Then extend those multipliers by zero on inactive constraints.
  exact extendActiveMultipliers_isMultiplier J c fStar hfStar lambdaA hStationarity hDualNonneg

end KKT
