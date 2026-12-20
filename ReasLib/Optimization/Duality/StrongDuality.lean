/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic
public import ReasLib.Optimization.Duality.Perturbation
public import ReasLib.Optimization.Duality.FeasibleSet
public import ReasLib.Optimization.Duality.Lagrangian
public import ReasLib.Optimization.Problems.ConvexProgram
public import ReasLib.Analysis.Convex.SubdifferentialExistence

/-!
# Strong Lagrangian duality for convex inequalities

Weak duality bounds the dual objective at every nonnegative multiplier by
the primal optimum. Under the Slater condition, the perturbation value
function has a subgradient at zero. Taking its negative coordinates
gives a feasible multiplier whose dual value equals the primal optimum,
proving both strong duality and dual attainment.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

universe u
noncomputable section
section
variable {E : Type u} [AddCommMonoid E] [Module ℝ E]
variable {m : ℕ}
variable {X XStar : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {fOpt : ℝ}
-- Local declaration justification (source-local notation): finite-dimensional multiplier notation is used throughout this source-derived API.
local notation "Λ" => EuclideanSpace ℝ (Fin m)
-- Local declaration justification (source-local notation): the dual objective abbreviation keeps theorem statements readable.
local notation "q" => lagrangian_dual_objective X f (dual_constraint_vector g)

lemma lagrangianDualObjective_le_primalOptimalValue_of_dualProblemFeasible
    {lam : Λ}
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (hlam : lam ∈ dual_problem_feasible_set m) :
    q lam ≤ (fOpt : EReal) := by
  rcases h_problem.slater_condition_on_X with ⟨xBar, hxBar, hgBar⟩
  have hq_ne_top : q lam ≠ ⊤ := by
    have hq_le :
        q lam ≤ ((lagrangian f (dual_constraint_vector g) lam xBar : ℝ) : EReal) := by
      rw [lagrangian_dual_objective_eq_sInf]
      exact sInf_le ⟨xBar, hxBar, rfl⟩
    exact ne_of_lt <| lt_of_le_of_lt hq_le (EReal.coe_lt_top _)
  by_cases hq_bot : q lam = ⊥
  · simp [hq_bot]
  · have hq_coe :
        (((q lam).toReal : ℝ) : EReal) = q lam := by
          rw [EReal.coe_toReal hq_ne_top hq_bot]
    have hq_real_lower :
        ∀ r ∈ f '' dual_projected_subgradient_feasible_set X g, (q lam).toReal ≤ r := by
      intro r hr
      rcases hr with ⟨x, hx, rfl⟩
      have hxX : x ∈ X := (mem_dual_projected_subgradient_feasible_set.mp hx).1
      have hxg : ∀ i : Fin m, g i x ≤ 0 := (mem_dual_projected_subgradient_feasible_set.mp hx).2
      have hlag_le_fx : lagrangian f (dual_constraint_vector g) lam x ≤ f x := by
        have hsum_nonpos : ∑ i, lam i * g i x ≤ 0 := by
          refine Finset.sum_nonpos ?_
          intro i hi
          exact mul_nonpos_of_nonneg_of_nonpos
            ((mem_dual_problem_feasible_set.mp hlam) i)
            (hxg i)
        simp [lagrangian_apply, dotProduct]
        linarith
      have hq_le_fxE : q lam ≤ (f x : EReal) := by
        have hq_le_lag :
            q lam ≤ ((lagrangian f (dual_constraint_vector g) lam x : ℝ) : EReal) := by
          rw [lagrangian_dual_objective_eq_sInf]
          exact sInf_le ⟨x, hxX, rfl⟩
        exact le_trans hq_le_lag (by exact_mod_cast hlag_le_fx)
      rw [← hq_coe] at hq_le_fxE
      exact EReal.coe_le_coe_iff.mp hq_le_fxE
    have hq_real_le_fOpt : (q lam).toReal ≤ fOpt :=
      h_problem.optimal_value_isGLB.2 hq_real_lower
    rw [← hq_coe]
    exact_mod_cast hq_real_le_fOpt

/-- the multiplier extracted from a subgradient of the perturbation
value function at the origin supports the primal objective below the corresponding Lagrangian
family. -/

lemma existsDualOptimalMultiplier_eq_fOpt
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt) :
    ∃ lamStar : Λ,
      lamStar ∈ dual_problem_feasible_set m ∧
        IsMaxOn q (dual_problem_feasible_set m) lamStar ∧
        q lamStar = (fOpt : EReal) := by
  let p := dualProjectedSubgradientPerturbationValue X f g
  have hp_convex : is_convex_function p :=
    dualProjectedSubgradientPerturbationValue_isConvex (X := X) (XStar := XStar) (f := f)
      (g := g) (fOpt := fOpt) h_problem
  have hzero_intrinsic :
      (0 : Λ) ∈ intrinsicInterior ℝ (effective_domain p) :=
    DualProjectedSubgradient.zero_mem_intrinsicInterior_effectiveDomain
      (X := X) (XStar := XStar) (f := f) (g := g) (fOpt := fOpt) h_problem
  rcases subdifferential_nonempty_at_relativeInterior_point p 0 hp_convex hzero_intrinsic with
    ⟨phi, hphi⟩
  let lamStar : Λ := dualProjectedSubgradientMultiplierOfFunctional phi
  have hlamStar_feasible : lamStar ∈ dual_problem_feasible_set m :=
    DualProjectedSubgradient.multiplier_mem_feasible_of_mem_subdifferential_zero
      (X := X) (XStar := XStar) (f := f) (g := g) (fOpt := fOpt) h_problem hphi
  have hq_ge : (fOpt : EReal) ≤ q lamStar := by
    rcases h_problem.slater_condition_on_X with ⟨xBar, hxBar, _⟩
    rw [lagrangian_dual_objective_eq_sInf]
    refine le_csInf ?_ ?_
    · exact ⟨_, Set.mem_image_of_mem
        (fun x : E ↦ ((lagrangian f (dual_constraint_vector g) lamStar x : ℝ) : EReal)) hxBar⟩
    · rintro _ ⟨x, hxX, rfl⟩
      simpa [lamStar] using
        primalOptimalValue_le_lagrangian_of_mem_subdifferential_zero
          (X := X) (XStar := XStar) (f := f) (g := g) (fOpt := fOpt) h_problem hphi x hxX
  have hq_le :
      q lamStar ≤ (fOpt : EReal) :=
    lagrangianDualObjective_le_primalOptimalValue_of_dualProblemFeasible
      (X := X) (XStar := XStar) (f := f) (g := g) (fOpt := fOpt) h_problem hlamStar_feasible
  have hq_eq : q lamStar = (fOpt : EReal) := le_antisymm hq_le hq_ge
  have hmax : IsMaxOn q (dual_problem_feasible_set m) lamStar := by
    -- Weak duality bounds every feasible dual value by the attained value at `lamStar`.
    rw [isMaxOn_iff]
    intro μ hμ
    have hμ_le :
        q μ ≤ (fOpt : EReal) :=
      lagrangianDualObjective_le_primalOptimalValue_of_dualProblemFeasible
        (X := X) (XStar := XStar) (f := f) (g := g) (fOpt := fOpt) h_problem hμ
    simpa [hq_eq] using hμ_le
  exact ⟨lamStar, hlamStar_feasible, hmax, hq_eq⟩

/- Theorem 8.20 is `source-facing`: it asserts strong duality and dual attainment for the
Chapter 8 inequality-constrained problem under Assumption 8.41. The canonical owners already
exist in the repository:

- `IsDualProjectedSubgradientProblem` for the standing assumptions,
- `lagrangian_dual_objective X f (dual_constraint_vector g)` for the dual objective `q`,
- `dual_problem_feasible_set m` for the nonnegative orthant `ℝ_+^m`.

The theorem therefore stays a thin bridge over those owners instead of redefining the problem
package, the feasible multiplier region, or the dual objective locally. Clause (2) keeps the
multiplier feasibility hypothesis explicit because `IsMaxOn` alone does not record that the
maximizer itself lies in the feasible set. -/

-- Proof sketch: apply the strong-duality theorem for convex inequality-constrained problems under
-- the Slater-type assumptions packaged by `h_problem`. This identifies the least upper bound of
-- the dual objective values over `dual_problem_feasible_set m` with the primal optimal value.
/-- Theorem 8.20 (1): under Assumption 8.41, if `qOpt` is the optimal value of the dual problem
`max {q(λ) : λ ∈ ℝ_+^m}`, then `qOpt = fOpt`. -/
theorem dual_projected_subgradient_problem_strong_duality
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    {qOpt : EReal}
    (hdual_value : IsLUB (q '' dual_problem_feasible_set m) qOpt) :
    qOpt = (fOpt : EReal) := by
  obtain ⟨lamStar, hlamStar, -, hqStar⟩ :=
    existsDualOptimalMultiplier_eq_fOpt
      (X := X) (XStar := XStar) (f := f) (g := g) (fOpt := fOpt) h_problem
  have hfOpt_le : (fOpt : EReal) ≤ qOpt := by
    -- The attained dual value belongs to the image set governed by the supplied `IsLUB`.
    have hmem : q lamStar ∈ q '' dual_problem_feasible_set m :=
      Set.mem_image_of_mem q hlamStar
    simpa [hqStar] using hdual_value.1 hmem
  have hqOpt_le : qOpt ≤ (fOpt : EReal) := by
    -- Weak duality shows that `fOpt` is an upper bound on the whole dual image set.
    refine hdual_value.2 ?_
    intro y hy
    rcases hy with ⟨lam, hlam, rfl⟩
    exact lagrangianDualObjective_le_primalOptimalValue_of_dualProblemFeasible
      (X := X) (XStar := XStar) (f := f) (g := g) (fOpt := fOpt) h_problem hlam
  exact le_antisymm hqOpt_le hfOpt_le

-- Proof sketch: apply the dual-attainment part of the strong-duality theorem for convex
-- inequality-constrained problems under `h_problem` to obtain a nonnegative multiplier whose dual
-- objective value is `qOpt`, then record both its feasibility and maximality on
-- `dual_problem_feasible_set m`.
/-- Theorem 8.20 (2): under Assumption 8.41, the dual problem attains the optimal value `qOpt`
at some nonnegative multiplier `λ* ∈ ℝ_+^m`. -/
theorem dual_projected_subgradient_problem_dual_attainment
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    {qOpt : EReal}
    (hdual_value : IsLUB (q '' dual_problem_feasible_set m) qOpt) :
    ∃ lamStar : Λ,
      lamStar ∈ dual_problem_feasible_set m ∧
        IsMaxOn q (dual_problem_feasible_set m) lamStar ∧
        q lamStar = qOpt := by
  obtain ⟨lamStar, hlamStar, hmax, hqStar⟩ :=
    existsDualOptimalMultiplier_eq_fOpt
      (X := X) (XStar := XStar) (f := f) (g := g) (fOpt := fOpt) h_problem
  have hstrong :
      qOpt = (fOpt : EReal) :=
    dual_projected_subgradient_problem_strong_duality
      (X := X) (XStar := XStar) (f := f) (g := g) (fOpt := fOpt) h_problem hdual_value
  -- Reuse the attained `fOpt`-valued dual maximizer and rewrite the value through strong duality.
  refine ⟨lamStar, hlamStar, hmax, ?_⟩
  rw [hqStar, ← hstrong]


end
