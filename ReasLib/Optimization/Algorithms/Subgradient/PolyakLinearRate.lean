/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Subgradient.PolyakRun
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import ReasLib.Analysis.Convergence.GeometricRate
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear convergence for relaxed Polyak steps

A bound on subgradient norms and a linear lower bound on the objective gap in
terms of distance to the minimizer set give a one-step contraction of that
distance. For relaxation `λ ∈ (0, 2)`, the contraction factor is
`√(1 - λ (2 - λ) (cHat / cBar)²)`, where `cHat` is the error-bound constant
and `cBar` is the norm bound. In finite dimensions the iterates converge to a
minimizer with a geometric bound on their norm error.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

@[expose] public section

noncomputable section

open Filter Metric

universe u

/-- The linear rate `q = (1 - λ * (2 - λ) * (cHat / cBar)^2)^(1 / 2)` for relaxed Polyak steps. -/
def polyakSubgradientLinearRate (lam cBar cHat : ℝ) : ℝ :=
  Real.sqrt (1 - lam * (2 - lam) * (cHat / cBar) ^ (2 : ℕ))

/-- Unfolding `polyakSubgradientLinearRate lam cBar cHat` gives the square-root formula for the contraction factor. -/
@[simp] theorem polyakSubgradientLinearRate_eq (lam cBar cHat : ℝ) :
    polyakSubgradientLinearRate lam cBar cHat =
      Real.sqrt (1 - lam * (2 - lam) * (cHat / cBar) ^ (2 : ℕ)) :=
  rfl

section

variable {E : Type u} [NormedAddCommGroup E]

/-- `HasPolyakSubgradientGeometricRate x xStar q` records the geometric estimate
`‖x (k + 1) - xStar‖ ≤ M * q ^ k` with some positive constant `M` and rate `q < 1`. -/
def HasPolyakSubgradientGeometricRate (x : ℕ → E) (xStar : E) (q : ℝ) : Prop :=
  q < 1 ∧
    ∃ M : Set.Ioi (0 : ℝ),
      ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ M.1 * q ^ k

/-- Unfolding `HasPolyakSubgradientGeometricRate x xStar q` gives the geometric estimate
with explicit `q < 1` and a positive constant `M`. -/
theorem hasPolyakSubgradientGeometricRate_iff
    (x : ℕ → E) (xStar : E) (q : ℝ) :
    HasPolyakSubgradientGeometricRate x xStar q ↔
      q < 1 ∧
        ∃ M : Set.Ioi (0 : ℝ),
          ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ M.1 * q ^ k :=
  Iff.rfl

end

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On the initial distance region, the uniform subgradient norm bound and the
linear error bound give a lower bound on the Polyak decrease term in terms of the
squared distance to the minimizer set. -/
private lemma polyak_decrease_term_ge_rate_sq_mul_infDist_sq
    (f : E → ℝ) (x : ℕ → E) (g : ℕ → StrongDual ℝ E) (lam cBar cHat : ℝ)
    (h_solution : (unconstrained_problem_solutions f).Nonempty)
    (hLam_pos : 0 < lam)
    (hLam_lt_two : lam < 2)
    (hcBar : 0 < cBar)
    (hcHat : 0 < cHat)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_subgradient_bound :
      ∀ z (ξ : StrongDual ℝ E),
        infDist z (unconstrained_problem_solutions f) ≤ infDist (x 1) (unconstrained_problem_solutions f) →
          ξ ∈ subdifferentialAt f z →
            ‖ξ‖ ≤ cBar)
    (h_error_bound :
      ∀ z : E,
        infDist z (unconstrained_problem_solutions f) ≤ infDist (x 1) (unconstrained_problem_solutions f) →
          cHat * infDist z (unconstrained_problem_solutions f) ≤ f z - iInf f)
    (k : ℕ)
    (hk_region : infDist (x (k + 1)) (unconstrained_problem_solutions f) ≤ infDist (x 1) (unconstrained_problem_solutions f))
    (hk : x (k + 1) ∉ unconstrained_problem_solutions f) :
    lam * (2 - lam) * (cHat / cBar) ^ 2 * infDist (x (k + 1)) (unconstrained_problem_solutions f) ^ 2 ≤
      lam * (2 - lam) * (f (x (k + 1)) - iInf f) ^ 2 / ‖g (k + 1)‖ ^ 2 := by
  let d : ℝ := infDist (x (k + 1)) (unconstrained_problem_solutions f)
  let gap : ℝ := f (x (k + 1)) - iInf f
  let gnorm : ℝ := ‖g (k + 1)‖
  have hgnorm_pos : 0 < gnorm := by
    -- Nonoptimal iterates cannot carry the zero subgradient, so the denominator is positive.
    dsimp [gnorm]
    exact norm_pos_iff.mpr <|
      IsPolyakSubgradientMethod.subgradient_ne_zero_of_not_optimal g h_method k hk
  have hgnorm_le : gnorm ≤ cBar := by
    -- The theorem hypotheses bound every subgradient on the invariant distance region.
    dsimp [gnorm]
    exact h_subgradient_bound _ _ hk_region (h_method.subgradient_mem k)
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]
    exact infDist_nonneg
  have hgap_nonneg : 0 ≤ gap := by
    -- The error bound gives the objective gap a nonnegative lower bound.
    dsimp [gap]
    exact le_trans (mul_nonneg hcHat.le hd_nonneg) (h_error_bound _ hk_region)
  have hratio :
      (cHat / cBar) * d ≤ gap / gnorm := by
    -- First divide the error bound by `cBar`, then enlarge the denominator to `‖g‖`.
    have herror_div :
        (cHat * d) / cBar ≤ gap / cBar := by
      exact div_le_div_of_nonneg_right (h_error_bound _ hk_region) hcBar.le
    have hdenom_mono :
        gap / cBar ≤ gap / gnorm := by
      exact div_le_div_of_nonneg_left hgap_nonneg hgnorm_pos hgnorm_le
    calc
      (cHat / cBar) * d = (cHat * d) / cBar := by
        field_simp [hcBar.ne']
      _ ≤ gap / cBar := herror_div
      _ ≤ gap / gnorm := hdenom_mono
  have hratio_sq :
      ((cHat / cBar) * d) ^ 2 ≤ (gap / gnorm) ^ 2 := by
    -- Square only after recording nonnegativity on both sides.
    refine (sq_le_sq₀ ?_ ?_).2 hratio
    · exact mul_nonneg (div_nonneg hcHat.le hcBar.le) hd_nonneg
    · exact div_nonneg hgap_nonneg hgnorm_pos.le
  have hfactor_nonneg : 0 ≤ lam * (2 - lam) := by
    nlinarith
  have hmul :
      lam * (2 - lam) * (((cHat / cBar) * d) ^ 2) ≤
        lam * (2 - lam) * ((gap / gnorm) ^ 2) := by
    exact mul_le_mul_of_nonneg_left hratio_sq hfactor_nonneg
  have hsq_right : (gap / gnorm) ^ 2 = gap ^ 2 / gnorm ^ 2 := by
    field_simp [pow_two, hgnorm_pos.ne']
  -- Multiply the squared bound by the nonnegative relaxation factor.
  calc
    lam * (2 - lam) * (cHat / cBar) ^ 2 * infDist (x (k + 1)) (unconstrained_problem_solutions f) ^ 2
        = lam * (2 - lam) * (((cHat / cBar) * d) ^ 2) := by
            dsimp [d]
            ring
    _ ≤ lam * (2 - lam) * ((gap / gnorm) ^ 2) := hmul
    _ = lam * (2 - lam) * gap ^ 2 / gnorm ^ 2 := by
          rw [hsq_right]
          ring

/-- For nonnegative `q`, `d` and `δ` and positive `ε`, the perturbation
`2 * d * δ + δ ^ 2` is absorbed into `(q * d + ε) ^ 2` when
`δ ≤ 1` and `δ ≤ ε ^ 2 / (2 * d + 1)`. -/
private lemma polyak_quadratic_perturbation_absorbed_by_epsilon
    {q d ε δ : ℝ}
    (hq_nonneg : 0 ≤ q)
    (hd_nonneg : 0 ≤ d)
    (hε_pos : 0 < ε)
    (hδ_nonneg : 0 ≤ δ)
    (hδ_le_one : δ ≤ 1)
    (hδ_le : δ ≤ ε ^ 2 / (2 * d + 1)) :
    q ^ 2 * d ^ 2 + 2 * d * δ + δ ^ 2 ≤ (q * d + ε) ^ 2 := by
  have hden_pos : 0 < 2 * d + 1 := by
    -- The denominator in the choice `δ := min 1 (ε^2 / (2 * d + 1))` is strictly positive.
    nlinarith
  have hδ_sq_le : δ ^ 2 ≤ δ := by
    -- Since `0 ≤ δ ≤ 1`, the quadratic perturbation is dominated by its linear part.
    have hmul : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ_le_one hδ_nonneg
    simpa [pow_two] using hmul
  have hsmall : 2 * d * δ + δ ^ 2 ≤ ε ^ 2 := by
    -- Multiply the upper bound on `δ` back by the positive denominator.
    have hmul :
        δ * (2 * d + 1) ≤ (ε ^ 2 / (2 * d + 1)) * (2 * d + 1) :=
      mul_le_mul_of_nonneg_right hδ_le hden_pos.le
    have hcancel :
        (ε ^ 2 / (2 * d + 1)) * (2 * d + 1) = ε ^ 2 := by
      field_simp [hden_pos.ne']
    have hprod : (2 * d + 1) * δ ≤ ε ^ 2 := by
      calc
        (2 * d + 1) * δ = δ * (2 * d + 1) := by ring
        _ ≤ (ε ^ 2 / (2 * d + 1)) * (2 * d + 1) := hmul
        _ = ε ^ 2 := hcancel
    calc
      2 * d * δ + δ ^ 2 = δ ^ 2 + 2 * d * δ := by ring
      _ ≤ δ + 2 * d * δ := by
        nlinarith [hδ_sq_le]
      _ = (2 * d + 1) * δ := by ring
      _ ≤ ε ^ 2 := hprod
  -- The absorbed perturbation fits inside the positive cross term of `(q * d + ε)^2`.
  have hcross_nonneg : 0 ≤ 2 * q * d * ε := by
    positivity
  calc
    q ^ 2 * d ^ 2 + 2 * d * δ + δ ^ 2 = q ^ 2 * d ^ 2 + (2 * d * δ + δ ^ 2) := by
      ring
    _ ≤ q ^ 2 * d ^ 2 + ε ^ 2 := by
      nlinarith [hsmall]
    _ ≤ q ^ 2 * d ^ 2 + 2 * q * d * ε + ε ^ 2 := by
      nlinarith [hcross_nonneg]
    _ = (q * d + ε) ^ 2 := by
      ring

/-- For relaxation in `(0, 2)`, the uniform positive subgradient norm bound and
linear error bound on the initial distance region give the prescribed one-step contraction
of the distance to the minimizer set within that region. -/
lemma polyak_infDist_contracts_once
    (f : E → ℝ) (x : ℕ → E) (g : ℕ → StrongDual ℝ E) (lam cBar cHat : ℝ)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_solution : (unconstrained_problem_solutions f).Nonempty)
    (hLam_pos : 0 < lam)
    (hLam_lt_two : lam < 2)
    (hcBar : 0 < cBar)
    (hcHat : 0 < cHat)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_subgradient_bound :
      ∀ z (ξ : StrongDual ℝ E),
        infDist z (unconstrained_problem_solutions f) ≤ infDist (x 1) (unconstrained_problem_solutions f) →
          ξ ∈ subdifferentialAt f z →
            ‖ξ‖ ≤ cBar)
    (h_error_bound :
      ∀ z : E,
        infDist z (unconstrained_problem_solutions f) ≤ infDist (x 1) (unconstrained_problem_solutions f) →
          cHat * infDist z (unconstrained_problem_solutions f) ≤ f z - iInf f) :
    ∀ k : ℕ,
      infDist (x (k + 1)) (unconstrained_problem_solutions f) ≤ infDist (x 1) (unconstrained_problem_solutions f) →
        infDist (x (k + 2)) (unconstrained_problem_solutions f) ≤
          polyakSubgradientLinearRate lam cBar cHat * infDist (x (k + 1)) (unconstrained_problem_solutions f) := by
  intro k hk_region
  let _ := h_convex
  let d : ℝ := infDist (x (k + 1)) (unconstrained_problem_solutions f)
  let gap : ℝ := f (x (k + 1)) - iInf f
  let q : ℝ := polyakSubgradientLinearRate lam cBar cHat
  have hd_nonneg : 0 ≤ d := by
    -- The distance to the optimal solution set is always nonnegative.
    dsimp [d]
    exact infDist_nonneg
  have hgap_nonneg : 0 ≤ gap := by
    -- Every objective value dominates the optimal value once the solution set is nonempty.
    dsimp [gap]
    exact sub_nonneg.mpr (iInf_le_of_nonempty_solutions f h_solution (x (k + 1)))
  by_cases hk : x (k + 1) ∈ unconstrained_problem_solutions f
  · -- At an optimal iterate the Polyak recursion stays fixed, so the contraction is trivial.
    have hq_nonneg : 0 ≤ q := by
      dsimp [q, polyakSubgradientLinearRate]
      exact Real.sqrt_nonneg _
    calc
      infDist (x (k + 2)) (unconstrained_problem_solutions f) = 0 := by
        simpa [h_method.iterate_succ_of_optimal k hk] using
          (infDist_zero_of_mem hk : infDist (x (k + 1)) (unconstrained_problem_solutions f) = 0)
      _ ≤ q * infDist (x (k + 1)) (unconstrained_problem_solutions f) := by
        have : 0 ≤ q * infDist (x (k + 1)) (unconstrained_problem_solutions f) := by
          exact mul_nonneg hq_nonneg infDist_nonneg
        simpa using this
  · -- Prove the contraction by comparing with a minimizer arbitrarily close to the distance infimum.
    have hgap_le :
        gap ≤ ‖g (k + 1)‖ * d := by
      -- Control the gap using the distance to the minimizer set.
      dsimp [gap, d]
      simpa using
        objectiveGap_le_subgradientNorm_mul_infDist f h_solution (h_method.subgradient_mem k)
    have hd_pos : 0 < d := by
      -- If `d = 0`, then the gap bound would force the current iterate to be optimal.
      have hd_ne : d ≠ 0 := by
        intro hd_zero
        have hgap_zero : gap = 0 := by
          have hgap_nonpos : gap ≤ 0 := by
            simpa [d, hd_zero] using hgap_le
          exact le_antisymm hgap_nonpos hgap_nonneg
        apply hk
        exact (mem_unconstrained_problem_solutions_iff_eq_iInf f h_solution (x (k + 1))).2
          (sub_eq_zero.mp hgap_zero)
      exact lt_of_le_of_ne hd_nonneg hd_ne.symm
    have hgnorm_le : ‖g (k + 1)‖ ≤ cBar := by
      -- The standing region hypothesis feeds the uniform subgradient bound.
      exact h_subgradient_bound _ _ hk_region (h_method.subgradient_mem k)
    have herror : cHat * d ≤ gap := by
      -- The error bound supplies the lower control of the objective gap by the distance.
      dsimp [d, gap]
      simpa using h_error_bound (x (k + 1)) hk_region
    have hcHat_mul_le : cHat * d ≤ cBar * d := by
      calc
        cHat * d ≤ gap := herror
        _ ≤ ‖g (k + 1)‖ * d := hgap_le
        _ ≤ cBar * d := mul_le_mul_of_nonneg_right hgnorm_le hd_nonneg
    have hcHat_le_cBar : cHat ≤ cBar := by
      -- Since the iterate is genuinely nonoptimal, the distance factor can be cancelled.
      nlinarith
    have hfactor_nonneg : 0 ≤ lam * (2 - lam) := by
      nlinarith
    have hratio_nonneg : 0 ≤ cHat / cBar := by
      exact div_nonneg hcHat.le hcBar.le
    have hratio_le_one : cHat / cBar ≤ 1 := by
      exact (div_le_iff₀ hcBar).2 <| by simpa using hcHat_le_cBar
    have hratio_sq_le_one : (cHat / cBar) ^ (2 : ℕ) ≤ 1 := by
      nlinarith [hratio_nonneg, hratio_le_one]
    have hprod_le_one : lam * (2 - lam) * (cHat / cBar) ^ (2 : ℕ) ≤ 1 := by
      have hlam_le_one : lam * (2 - lam) ≤ 1 := by
        nlinarith [sq_nonneg (lam - 1)]
      have hmul :
          lam * (2 - lam) * (cHat / cBar) ^ (2 : ℕ) ≤
            lam * (2 - lam) * 1 := by
        exact mul_le_mul_of_nonneg_left hratio_sq_le_one hfactor_nonneg
      exact le_trans (by simpa using hmul) hlam_le_one
    have hrad_nonneg :
        0 ≤ 1 - lam * (2 - lam) * (cHat / cBar) ^ (2 : ℕ) := by
      nlinarith
    have hq_nonneg : 0 ≤ q := by
      dsimp [q, polyakSubgradientLinearRate]
      exact Real.sqrt_nonneg _
    have hq_sq :
        q ^ (2 : ℕ) = 1 - lam * (2 - lam) * (cHat / cBar) ^ (2 : ℕ) := by
      dsimp [q, polyakSubgradientLinearRate]
      simpa [pow_two] using Real.sq_sqrt hrad_nonneg
    refine le_of_forall_pos_lt_add' ?_
    intro ε hε_pos
    let δ : ℝ := min 1 (ε ^ (2 : ℕ) / (2 * d + 1))
    have hden_pos : 0 < 2 * d + 1 := by
      nlinarith
    have hδ_nonneg : 0 ≤ δ := by
      dsimp [δ]
      refine le_min zero_le_one ?_
      positivity
    have hδ_le_one : δ ≤ 1 := by
      dsimp [δ]
      exact min_le_left _ _
    have hδ_le : δ ≤ ε ^ (2 : ℕ) / (2 * d + 1) := by
      dsimp [δ]
      exact min_le_right _ _
    have hδ_pos : 0 < δ := by
      -- The perturbation choice is strictly positive because `ε > 0`.
      dsimp [δ]
      have hfrac_pos : 0 < ε ^ (2 : ℕ) / (2 * d + 1) := by
        positivity
      exact lt_min zero_lt_one hfrac_pos
    rcases (Metric.infDist_lt_iff h_solution).1 (lt_add_of_pos_right d hδ_pos) with
      ⟨y, hy, hy_dist⟩
    have hdist_sq_lt : ‖x (k + 1) - y‖ ^ 2 < (d + δ) ^ 2 := by
      -- Squaring preserves the strict inequality because both sides are nonnegative.
      rw [dist_eq_norm] at hy_dist
      have h_rhs_nonneg : 0 ≤ d + δ := add_nonneg hd_nonneg hδ_nonneg
      exact (sq_lt_sq₀ (norm_nonneg _) h_rhs_nonneg).2 hy_dist
    have hdecrease :
        lam * (2 - lam) * (cHat / cBar) ^ (2 : ℕ) * d ^ (2 : ℕ) ≤
          lam * (2 - lam) * (f (x (k + 1)) - iInf f) ^ (2 : ℕ) / ‖g (k + 1)‖ ^ (2 : ℕ) := by
      -- The error-bound term rewrites exactly into the target rate factor on `d`.
      dsimp [d]
      simpa using
        polyak_decrease_term_ge_rate_sq_mul_infDist_sq f x g lam cBar cHat h_solution
          hLam_pos hLam_lt_two hcBar hcHat h_method h_subgradient_bound h_error_bound
          k hk_region hk
    have hstep_sq :
        ‖x (k + 2) - y‖ ^ 2 ≤
          ‖x (k + 1) - y‖ ^ 2 -
            lam * (2 - lam) * (cHat / cBar) ^ (2 : ℕ) * d ^ (2 : ℕ) := by
      -- Replace the decrease term by its lower geometric-rate bound.
      have hsq :=
        polyak_sqdist_step_le f x g lam h_solution hLam_pos h_method hy k hk
      nlinarith
    have hsq_lt :
        ‖x (k + 2) - y‖ ^ 2 <
          q ^ (2 : ℕ) * d ^ (2 : ℕ) + 2 * d * δ + δ ^ (2 : ℕ) := by
      calc
        ‖x (k + 2) - y‖ ^ 2
            ≤ ‖x (k + 1) - y‖ ^ 2 -
                lam * (2 - lam) * (cHat / cBar) ^ (2 : ℕ) * d ^ (2 : ℕ) := hstep_sq
        _ < (d + δ) ^ (2 : ℕ) -
              lam * (2 - lam) * (cHat / cBar) ^ (2 : ℕ) * d ^ (2 : ℕ) := by
                nlinarith [hdist_sq_lt]
        _ = q ^ (2 : ℕ) * d ^ (2 : ℕ) + 2 * d * δ + δ ^ (2 : ℕ) := by
              rw [hq_sq]
              ring
    have habsorb :
        q ^ (2 : ℕ) * d ^ (2 : ℕ) + 2 * d * δ + δ ^ (2 : ℕ) ≤ (q * d + ε) ^ (2 : ℕ) :=
      polyak_quadratic_perturbation_absorbed_by_epsilon hq_nonneg hd_nonneg hε_pos hδ_nonneg
        hδ_le_one hδ_le
    have hy_next_dist : dist (x (k + 2)) y < q * d + ε := by
      -- The absorbed squared estimate gives the desired strict distance estimate.
      rw [dist_eq_norm]
      have h_rhs_nonneg : 0 ≤ q * d + ε := by
        positivity
      have hsq_final :
          ‖x (k + 2) - y‖ ^ 2 < (q * d + ε) ^ (2 : ℕ) :=
        lt_of_lt_of_le hsq_lt habsorb
      exact (sq_lt_sq₀ (norm_nonneg _) h_rhs_nonneg).1 hsq_final
    calc
      infDist (x (k + 2)) (unconstrained_problem_solutions f) ≤ dist (x (k + 2)) y := Metric.infDist_le_dist_of_mem hy
      _ < q * d + ε := hy_next_dist
      _ = polyakSubgradientLinearRate lam cBar cHat * infDist (x (k + 1)) (unconstrained_problem_solutions f) + ε := by
        simp [q, d]

/-- The Polyak contraction factor is less than one when `0 < lam < 2` and
`cBar` and `cHat` are positive. -/
lemma polyakSubgradientLinearRate_lt_one
    {lam cBar cHat : ℝ}
    (hLam_pos : 0 < lam)
    (hLam_lt_two : lam < 2)
    (hcBar : 0 < cBar)
    (hcHat : 0 < cHat) :
    polyakSubgradientLinearRate lam cBar cHat < 1 := by
  let r : ℝ := 1 - lam * (2 - lam) * (cHat / cBar) ^ (2 : ℕ)
  have hprod_pos : 0 < lam * (2 - lam) * (cHat / cBar) ^ (2 : ℕ) := by
    have hratio_pos : 0 < cHat / cBar := div_pos hcHat hcBar
    positivity
  have hr_lt_one : r < 1 := by
    dsimp [r]
    nlinarith
  by_cases hr_nonneg : 0 ≤ r
  · -- If the radicand is nonnegative, `sqrt` preserves the strict upper bound by `1`.
    have hq_sq_lt : polyakSubgradientLinearRate lam cBar cHat ^ (2 : ℕ) < 1 := by
      dsimp [polyakSubgradientLinearRate, r] at hr_nonneg hr_lt_one ⊢
      rw [Real.sq_sqrt hr_nonneg]
      simpa [pow_two] using hr_lt_one
    have habs : |polyakSubgradientLinearRate lam cBar cHat| < |(1 : ℝ)| :=
      (sq_lt_sq).1 <| by simpa [pow_two] using hq_sq_lt
    exact lt_of_le_of_lt (le_abs_self _) <| by simpa using habs
  · -- If the radicand is nonpositive, `sqrt` collapses to `0`, so the claim is immediate.
    have hr_nonpos : r ≤ 0 := le_of_not_ge hr_nonneg
    rw [polyakSubgradientLinearRate, Real.sqrt_eq_zero_of_nonpos hr_nonpos]
    norm_num

/-- For relaxation in `(0, 2)`, the uniform positive subgradient norm bound and
linear error bound on the initial distance region give a geometric upper bound on the
distance to the minimizer set, with the initial distance as coefficient. -/
lemma polyak_infDist_geometric_bound
    (f : E → ℝ) (x : ℕ → E) (g : ℕ → StrongDual ℝ E) (lam cBar cHat : ℝ)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_solution : (unconstrained_problem_solutions f).Nonempty)
    (hLam_pos : 0 < lam)
    (hLam_lt_two : lam < 2)
    (hcBar : 0 < cBar)
    (hcHat : 0 < cHat)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_subgradient_bound :
      ∀ z (ξ : StrongDual ℝ E),
        infDist z (unconstrained_problem_solutions f) ≤ infDist (x 1) (unconstrained_problem_solutions f) →
          ξ ∈ subdifferentialAt f z →
            ‖ξ‖ ≤ cBar)
    (h_error_bound :
      ∀ z : E,
        infDist z (unconstrained_problem_solutions f) ≤ infDist (x 1) (unconstrained_problem_solutions f) →
          cHat * infDist z (unconstrained_problem_solutions f) ≤ f z - iInf f) :
    ∀ k : ℕ,
      infDist (x (k + 1)) (unconstrained_problem_solutions f) ≤
        (polyakSubgradientLinearRate lam cBar cHat) ^ k * infDist (x 1) (unconstrained_problem_solutions f) := by
  let q : ℝ := polyakSubgradientLinearRate lam cBar cHat
  have hq_nonneg : 0 ≤ q := by
    dsimp [q, polyakSubgradientLinearRate]
    exact Real.sqrt_nonneg _
  have hq_complement : 1 - (1 - q) = q := sub_sub_cancel _ _
  have hrate : HasGeometricRateOfConvergence
      (fun k : ℕ ↦ infDist (x (k + 1)) (unconstrained_problem_solutions f))
      (1 - q) (infDist (x 1) (unconstrained_problem_solutions f)) := by
    apply HasGeometricRateOfConvergence.of_step_bound (by linarith) le_rfl
    intro k
    rw [hq_complement]
    have hk_region :=
      polyak_infDist_le_initial f x g lam h_convex h_solution hLam_pos hLam_lt_two h_method k
    exact polyak_infDist_contracts_once f x g lam cBar cHat h_convex h_solution hLam_pos
      hLam_lt_two hcBar hcHat h_method h_subgradient_bound h_error_bound k hk_region
  intro k
  simpa only [hq_complement, mul_comm] using hrate.bound k

namespace IsPolyakSubgradientMethod

/-- For a convex objective attaining a minimum on a complete finite-dimensional real inner-product
space, a Polyak run with relaxation in `(0, 2)` converges to a global minimizer provided
every subgradient on the region of points at most as far from the minimizer set as the
initial iterate has norm at most `cBar` and the objective gap there is at least `cHat`
times the distance to the minimizer set, with both constants positive. The norm error
decays geometrically with factor `polyakSubgradientLinearRate lam cBar cHat`. -/
theorem exists_tendsto_with_geometricRate
    [FiniteDimensional ℝ E]
    (f : E → ℝ) (x : ℕ → E) (g : ℕ → StrongDual ℝ E) (lam cBar cHat : ℝ)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_solution : (unconstrained_problem_solutions f).Nonempty)
    (hLam_pos : 0 < lam)
    (hLam_lt_two : lam < 2)
    (hcBar : 0 < cBar)
    (hcHat : 0 < cHat)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_subgradient_bound :
      ∀ z (ξ : StrongDual ℝ E),
        infDist z (unconstrained_problem_solutions f) ≤ infDist (x 1) (unconstrained_problem_solutions f) →
          ξ ∈ subdifferentialAt f z →
            ‖ξ‖ ≤ cBar)
    (h_error_bound :
      ∀ z : E,
        infDist z (unconstrained_problem_solutions f) ≤ infDist (x 1) (unconstrained_problem_solutions f) →
          cHat * infDist z (unconstrained_problem_solutions f) ≤ f z - iInf f) :
    ∃ xStar ∈ unconstrained_problem_solutions f,
      Tendsto (fun k : ℕ ↦ x (k + 1)) atTop (nhds xStar) ∧
        HasPolyakSubgradientGeometricRate x xStar
          (polyakSubgradientLinearRate lam cBar cHat) := by
  let q : ℝ := polyakSubgradientLinearRate lam cBar cHat
  let C : ℝ := lam * infDist (x 1) (unconstrained_problem_solutions f)
  have hq_lt_one : q < 1 := by
    -- The rate is strictly below `1` under the standing positivity hypotheses.
    simpa [q] using polyakSubgradientLinearRate_lt_one hLam_pos hLam_lt_two hcBar hcHat
  have hq_nonneg : 0 ≤ q := by
    -- The rate is a square root, so it is automatically nonnegative.
    dsimp [q, polyakSubgradientLinearRate]
    exact Real.sqrt_nonneg _
  have hstep_geometric :
      ∀ k : ℕ, dist (x (k + 1)) (x (k + 2)) ≤ C * q ^ k := by
    intro k
    -- The one-step Polyak bound and the geometric `infDist` decay give a geometric step size.
    calc
      dist (x (k + 1)) (x (k + 2)) = ‖x (k + 2) - x (k + 1)‖ := by
        rw [dist_eq_norm, norm_sub_rev]
      _ ≤ lam * infDist (x (k + 1)) (unconstrained_problem_solutions f) := by
        simpa using polyak_step_norm_le_infDist f x g lam h_convex h_solution hLam_pos h_method k
      _ ≤ lam * (q ^ k * infDist (x 1) (unconstrained_problem_solutions f)) := by
        gcongr
        simpa [q] using
          polyak_infDist_geometric_bound f x g lam cBar cHat h_convex h_solution hLam_pos
            hLam_lt_two hcBar hcHat h_method h_subgradient_bound h_error_bound k
      _ = C * q ^ k := by
        dsimp [C]
        ring
  let u : ℕ → E := fun k ↦ x (k + 1)
  have hu_cauchy : CauchySeq u := by
    -- Geometrically summable successive differences make the reindexed iterate sequence Cauchy.
    simpa [u] using cauchySeq_of_le_geometric (f := u) q C hq_lt_one hstep_geometric
  rcases cauchySeq_tendsto_of_complete hu_cauchy with ⟨xStar, hu_tendsto⟩
  have hgap_geometric :
      ∀ k : ℕ, f (x (k + 1)) - iInf f ≤ cBar * q ^ k * infDist (x 1) (unconstrained_problem_solutions f) := by
    intro k
    have hk_gap :
        f (x (k + 1)) - iInf f ≤ ‖g (k + 1)‖ * infDist (x (k + 1)) (unconstrained_problem_solutions f) := by
      -- Every chosen subgradient bounds the current objective gap by the current `infDist`.
      simpa using
        objectiveGap_le_subgradientNorm_mul_infDist f h_solution (h_method.subgradient_mem k)
    have hk_region :
        infDist (x (k + 1)) (unconstrained_problem_solutions f) ≤ infDist (x 1) (unconstrained_problem_solutions f) :=
      polyak_infDist_le_initial f x g lam h_convex h_solution hLam_pos hLam_lt_two h_method k
    have hk_norm :
        ‖g (k + 1)‖ ≤ cBar :=
      h_subgradient_bound _ _ hk_region (h_method.subgradient_mem k)
    have hk_infDist :
        infDist (x (k + 1)) (unconstrained_problem_solutions f) ≤ q ^ k * infDist (x 1) (unconstrained_problem_solutions f) := by
      simpa [q] using
        polyak_infDist_geometric_bound f x g lam cBar cHat h_convex h_solution hLam_pos
          hLam_lt_two hcBar hcHat h_method h_subgradient_bound h_error_bound k
    have hk_infDist_nonneg : 0 ≤ infDist (x (k + 1)) (unconstrained_problem_solutions f) := infDist_nonneg
    calc
      f (x (k + 1)) - iInf f ≤ ‖g (k + 1)‖ * infDist (x (k + 1)) (unconstrained_problem_solutions f) := hk_gap
      _ ≤ cBar * infDist (x (k + 1)) (unconstrained_problem_solutions f) := by
        gcongr
      _ ≤ cBar * (q ^ k * infDist (x 1) (unconstrained_problem_solutions f)) := by
        gcongr
      _ = cBar * q ^ k * infDist (x 1) (unconstrained_problem_solutions f) := by ring
  have hpow_tendsto_zero : Tendsto (fun k : ℕ ↦ q ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
  have hgap_upper_tendsto_zero :
      Tendsto (fun k : ℕ ↦ cBar * q ^ k * infDist (x 1) (unconstrained_problem_solutions f)) atTop (nhds 0) := by
    -- Multiplying the geometric rate by a fixed constant preserves convergence to `0`.
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (Filter.Tendsto.const_mul (cBar * infDist (x 1) (unconstrained_problem_solutions f)) hpow_tendsto_zero)
  have hgap_tendsto_zero :
      Tendsto (fun k : ℕ ↦ f (x (k + 1)) - iInf f) atTop (nhds 0) := by
    -- The nonnegative objective gap is squeezed between `0` and the geometric majorant.
    refine squeeze_zero
      (fun k ↦ sub_nonneg.mpr (iInf_le_of_nonempty_solutions f h_solution (x (k + 1))))
      hgap_geometric hgap_upper_tendsto_zero
  have hcontAt : ContinuousAt f xStar := by
    -- Convexity on `univ` gives continuity at the limit point.
    have h_univ_nhds : Set.univ ∈ nhds xStar := by simp
    exact (h_convex.continuousOn isOpen_univ).continuousAt h_univ_nhds
  have hf_tendsto_limit :
      Tendsto (fun k : ℕ ↦ f (x (k + 1))) atTop (nhds (f xStar)) := by
    -- Continuity transports the iterate convergence through the objective.
    change Tendsto (f ∘ u) atTop (nhds (f xStar))
    exact hcontAt.tendsto.comp hu_tendsto
  have hf_tendsto_opt :
      Tendsto (fun k : ℕ ↦ f (x (k + 1))) atTop (nhds (iInf f)) := by
    -- The vanishing gap means the objective values themselves converge to `iInf f`.
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hgap_tendsto_zero.add_const (iInf f)
  have hxStar_eq : f xStar = iInf f :=
    tendsto_nhds_unique hf_tendsto_limit hf_tendsto_opt
  have hxStar_mem : xStar ∈ unconstrained_problem_solutions f :=
    (mem_unconstrained_problem_solutions_iff_eq_iInf f h_solution xStar).2 hxStar_eq
  have hone_sub_q_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg hLam_pos.le infDist_nonneg
  have htail :
      ∀ k : ℕ, dist (u k) xStar ≤ C * q ^ k / (1 - q) := by
    intro k
    -- The same geometric step estimate controls the distance to the limit.
    simpa using
      dist_le_of_le_geometric_of_tendsto (f := u) q C hq_lt_one hstep_geometric hu_tendsto k
  let M : Set.Ioi (0 : ℝ) :=
    ⟨C / (1 - q) + 1, by
      have hC_div_nonneg : 0 ≤ C / (1 - q) := div_nonneg hC_nonneg hone_sub_q_pos.le
      have h_one_le : (1 : ℝ) ≤ C / (1 - q) + 1 := by
        exact le_add_of_nonneg_left hC_div_nonneg
      exact lt_of_lt_of_le zero_lt_one h_one_le⟩
  refine ⟨xStar, hxStar_mem, ?_, ?_⟩
  · -- Return the convergence of `x (k + 1)`.
    simpa [u] using hu_tendsto
  · refine ⟨hq_lt_one, M, ?_⟩
    intro k
    have hpow_nonneg : 0 ≤ q ^ k := pow_nonneg hq_nonneg _
    have hcoeff_le : C / (1 - q) ≤ M.1 := by
      dsimp [M]
      linarith
    -- The geometric tail bound is dominated by the chosen positive witness `M`.
    calc
      ‖x (k + 1) - xStar‖ = dist (u k) xStar := by
        change ‖u k - xStar‖ = dist (u k) xStar
        rw [dist_eq_norm]
      _ ≤ C * q ^ k / (1 - q) := htail k
      _ = (C / (1 - q)) * q ^ k := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
      _ ≤ M.1 * q ^ k := by
        exact mul_le_mul_of_nonneg_right hcoeff_le hpow_nonneg

end IsPolyakSubgradientMethod
