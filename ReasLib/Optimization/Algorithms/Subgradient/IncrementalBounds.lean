/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.BigOperators.FiniteSum
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.Data.EReal.FiniteSum
public import ReasLib.Optimization.Algorithms.Subgradient.Incremental
public import ReasLib.Optimization.Algorithms.Subgradient.ProjectedAssumptions
public import ReasLib.Optimization.Problems.ConstrainedProblem
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.SubdifferentialBounded
import ReasLib.Analysis.MetricSpace.Lipschitz
import ReasLib.Optimization.Algorithms.Subgradient.FundamentalInequality

/-!
# Bounds for incremental projected subgradient steps

Each component of the finite-sum objective is finite on the feasible set, where
the real objective value is the sum of the real component values. With a
common subgradient norm bound `L`, stage `i` of a cycle stays within
`i * t_k * L` of its starting point.

The one-cycle squared-distance bound subtracts twice the stepsize times the
objective gap at the start of the cycle. Its error term is `t_k² m² L²`,
where `m` is the number of components. The proof telescopes the estimates
for the projected inner updates and bounds the change in component values
between the start of the cycle and their evaluation points.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

public section

universe u

open InnerProductSpace (toDualMap)
open scoped BigOperators

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable {m : ℕ}
variable {fi : Fin m → E → EReal} {C XStar : Set E} {fOpt : ℝ}
variable [h_problem : IsConstrainedConvexProblem (finite_sum_objective fi) C XStar fOpt]
variable (h_incremental : IncrementalProjectedSubgradientAssumptions fi C)
variable (g : ℕ → C → Fin m → E) (t : ℕ → ℝ) (x0 : C)

include h_problem h_incremental

omit [CompleteSpace E] h_problem in
/-- Whenever the aggregate finite-sum objective is finite at `x`, each
component value `fi i x` is also finite. -/
lemma componentValue_neTop_of_sumDomain
    {x : E} (hx : x ∈ effective_domain (finite_sum_objective fi)) (i : Fin m) :
    fi i x ≠ ⊤ := by
  have hsum : finite_sum_objective fi = (fun y ↦ ∑ j, fi j y) :=
    funext (finite_sum_objective_apply fi)
  rw [hsum, effectiveDomain_fintype_sum_eq_iInter_of_forall_neBot fi
    (fun j ↦ (h_incremental.proper j).ne_bot)] at hx
  exact mem_effective_domain_iff_ne_top.mp (Set.mem_iInter.mp hx i)

/-- Every feasible point has finite value for each component objective
`fi i`. -/
lemma componentValue_neTop_of_feasible
    {x : E} (hx : x ∈ C) (i : Fin m) :
    fi i x ≠ ⊤ := by
  have hx_sum_dom : x ∈ effective_domain (finite_sum_objective fi) := by
    -- Feasibility places `x` in the interior of the aggregate effective domain.
    exact interior_subset (h_problem.feasible_subset_interior_effective_domain hx)
  exact componentValue_neTop_of_sumDomain
    (h_incremental := h_incremental) hx_sum_dom i

/-- On `C`, the aggregate extended-real value is the coercion of the real
sum of the component values. -/
lemma finiteSumObjective_eq_coe_sum_componentToReal
    {x : E} (hx : x ∈ C) :
    (finite_sum_objective fi) x = ((((∑ i : Fin m, (fi i x).toReal) : ℝ)) : EReal) := by
  rw [finite_sum_objective_apply]
  exact EReal.finset_sum_eq_coe_sum_toReal Finset.univ (fun i ↦ fi i x)
    (fun i _ ↦ componentValue_neTop_of_feasible
      (h_problem := h_problem) (h_incremental := h_incremental) hx i)
    (fun i _ ↦ (h_incremental.proper i).ne_bot x)

/-- Every feasible point lies in the interior of the effective domain of
each component objective `fi i`. -/
lemma componentInteriorEffectiveDomain_of_feasible
    {x : E} (hx : x ∈ C) (i : Fin m) :
    x ∈ interior (effective_domain (fi i)) := by
  have hx_int :
      x ∈ interior (effective_domain (finite_sum_objective fi)) :=
    h_problem.feasible_subset_interior_effective_domain hx
  refine interior_mono ?_ hx_int
  intro y hy
  exact lt_top_iff_ne_top.mpr
    (componentValue_neTop_of_sumDomain
      (h_incremental := h_incremental) hy i)

/-- Every feasible point has finite value for each component objective
`fi i`. -/
lemma componentEffectiveDomain_of_feasible
    {x : E} (hx : x ∈ C) (i : Fin m) :
    x ∈ effective_domain (fi i) := by
  -- The componentwise finiteness bridge is exactly the non-`⊤` fact proved above.
  exact lt_top_iff_ne_top.mpr
    (componentValue_neTop_of_feasible
      (h_problem := h_problem) (h_incremental := h_incremental) hx i)

/-- On the feasible set `C`, the real value of the finite-sum objective is
the sum of the real values of its components. -/
lemma finiteSumObjective_toReal_eq_sum_componentToReal
    {x : E} (hx : x ∈ C) :
    ((finite_sum_objective fi) x).toReal = ∑ i : Fin m, (fi i x).toReal := by
  -- Apply `EReal.toReal` to the stronger aggregate normalization lemma.
  simpa using congrArg EReal.toReal
    (finiteSumObjective_eq_coe_sum_componentToReal
      (h_problem := h_problem) (h_incremental := h_incremental) hx)

/-- One projected inner update yields the quadratic descent estimate for
the current component objective. -/
lemma incrementalInnerStage_sqdistStep
    (h_subgrad :
      ∀ k (i : Fin m),
        toDualMap ℝ E (g k (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) i) ∈ strongDualSubdifferential (fi i) (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i))
    (h_stepsize_pos : ∀ n, 0 < t n)
    (k : ℕ) {i : ℕ} (hi : i < m) {xStar : E} (hxStarC : xStar ∈ C) :
    ‖(incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g k
        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) (i + 1)) - xStar‖ ^ (2 : ℕ) ≤
      ‖(incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) - xStar‖ ^ (2 : ℕ) -
        2 * t k * ((fi ⟨i, hi⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal - (fi ⟨i, hi⟩ xStar).toReal) +
          (t k) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ) := by
  let ii : Fin m := ⟨i, hi⟩
  let xki : C := (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex t g k
      (incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)
  let stageDir : E := g k xki ii
  have ht_nonneg : 0 ≤ t k := (h_stepsize_pos k).le
  have hxkip1 :
      (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) (i + 1)) =
        metricProjection C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex ((xki : E) - t k • stageDir) := by
    -- Alias the current stage so the successor rewrite stays short and stable.
    simpa [ii, xki, stageDir] using
      (incremental_projected_subgradient_method_inner_succ
        C h_problem.feasible_nonempty h_problem.feasible_closed h_problem.feasible_convex
        t g x0 k (i := i) hi)
  have hxStar_proj :
      (metricProjection C h_problem.feasible_nonempty h_problem.feasible_closed
        h_problem.feasible_convex xStar : E) = xStar := by
    -- The comparison point is feasible, so projecting it does nothing.
    simpa [projectionPoint] using
      projectionPoint_eq_self_of_mem C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex hxStarC
  have hdist :
      ‖(incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) (i + 1)) - xStar‖ ≤ ‖((xki : E) - t k • stageDir) - xStar‖ := by
    -- Nonexpansiveness reduces the projected step to the explicit affine update.
    simpa [hxkip1, hxStar_proj, dist_eq_norm] using
      LipschitzWith.dist_le_mul
        (metricProjection_nonexpansive C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex)
        ((xki : E) - t k • stageDir) xStar
  have hsq :
      ‖(incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) (i + 1)) - xStar‖ ^ (2 : ℕ) ≤ ‖((xki : E) - t k • stageDir) - xStar‖ ^ (2 : ℕ) := by
    -- Squaring preserves the norm inequality because both sides are nonnegative.
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact hdist
  have hxki_dom : (xki : E) ∈ effective_domain (fi ii) := by
    -- Every inner iterate stays feasible, hence every component value is finite there.
    exact componentEffectiveDomain_of_feasible
      (h_problem := h_problem) (h_incremental := h_incremental) xki.property ii
  have hxStar_dom : xStar ∈ effective_domain (fi ii) := by
    -- The same feasible-domain finiteness bridge applies to the comparison point.
    exact componentEffectiveDomain_of_feasible
      (h_problem := h_problem) (h_incremental := h_incremental) hxStarC ii
  have hsub :
      (toDualMap ℝ E stageDir : Module.Dual ℝ E) ∈ subdifferential (fi ii) (xki : E) := by
    -- Rewrite the selected strong-dual stage direction to the owner subdifferential API.
    simpa [ii, xki, stageDir, mem_strongDualSubdifferential] using h_subgrad k ii
  have hgap_le_inner :
      (fi ii xki).toReal - (fi ii xStar).toReal ≤ inner ℝ ((xki : E) - xStar) stageDir := by
    have hsub_real :
        (toDualMap ℝ E stageDir : Module.Dual ℝ E) (xStar - (xki : E)) ≤
          (fi ii xStar).toReal - (fi ii xki).toReal := by
      -- The componentwise subgradient inequality controls the optimality gap at the stage point.
      exact subgradient_eval_le_toReal_sub (fi ii) (xki : E) xStar
        (fun z hz ↦ (h_incremental.proper ii).ne_bot z) hxki_dom hxStar_dom hsub
    have hinner_neg :
        (toDualMap ℝ E stageDir : Module.Dual ℝ E) (xStar - (xki : E)) =
          -inner ℝ ((xki : E) - xStar) stageDir := by
      change inner ℝ stageDir (xStar - (xki : E)) = -inner ℝ ((xki : E) - xStar) stageDir
      have hrewrite : xStar - (xki : E) = -(((xki : E) - xStar)) := by
        abel
      rw [hrewrite, inner_neg_right, real_inner_comm]
    -- Reorient the displacement so the inner product matches the square-expansion term.
    rw [hinner_neg] at hsub_real
    linarith
  have hstage_norm :
      ‖stageDir‖ ≤ h_incremental.L := by
    have hstrong :
        toDualMap ℝ E stageDir ∈ strongDualSubdifferential (fi ii) (xki : E) := by
      simpa [ii, xki, stageDir] using h_subgrad k ii
    -- The common subgradient bound controls every selected component subgradient on the feasible set.
    simpa [stageDir] using
      h_incremental.norm_le (x := (xki : E)) (g := toDualMap ℝ E stageDir) xki.property hstrong
  have hstage_sq :
      ‖stageDir‖ ^ (2 : ℕ) ≤ h_incremental.L ^ (2 : ℕ) := by
    -- Squaring preserves the common norm bound.
    nlinarith [hstage_norm, norm_nonneg stageDir, sq_nonneg h_incremental.L]
  have hexpand :
      ‖((xki : E) - t k • stageDir) - xStar‖ ^ (2 : ℕ) =
        ‖(xki : E) - xStar‖ ^ (2 : ℕ) -
          2 * t k * inner ℝ ((xki : E) - xStar) stageDir +
            (t k) ^ (2 : ℕ) * ‖stageDir‖ ^ (2 : ℕ) := by
    have hrewrite :
        ((xki : E) - t k • stageDir) - xStar = ((xki : E) - xStar) - t k • stageDir := by
      abel
    -- Expand the squared norm of the explicit affine step.
    rw [hrewrite, norm_sub_sq_real]
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
    ring
  have hstep_gap :
      ‖((xki : E) - t k • stageDir) - xStar‖ ^ (2 : ℕ) ≤
        ‖(xki : E) - xStar‖ ^ (2 : ℕ) -
          2 * t k * ((fi ii xki).toReal - (fi ii xStar).toReal) +
            (t k) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ) := by
    -- Substitute the subgradient gap bound and the common norm bound into the square expansion.
    rw [hexpand]
    nlinarith
  exact hsq.trans hstep_gap

/-- The `i`-th inner stage stays within `i * t_k * L` of the outer iterate
`x^k`. -/
lemma incrementalInnerStage_distBase_le
    (h_subgrad :
      ∀ k (i : Fin m),
        toDualMap ℝ E (g k (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) i) ∈ strongDualSubdifferential (fi i) (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i))
    (h_stepsize_pos : ∀ n, 0 < t n)
    (k : ℕ) :
    ∀ {i : ℕ}, i ≤ m → ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g k
        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ ≤ (i : ℝ) * t k * h_incremental.L := by
  intro i hi_le
  induction i with
  | zero =>
      -- Stage `0` is exactly the outer iterate, so the drift vanishes.
      rw [incremental_projected_subgradient_method_inner_zero]
      simp
  | succ i ih =>
      have hi_lt : i < m := Nat.lt_of_succ_le hi_le
      have ht_nonneg : 0 ≤ t k := (h_stepsize_pos k).le
      let ii : Fin m := ⟨i, hi_lt⟩
      let xki : C := (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)
      let stageDir : E := g k xki ii
      have hxki1 :
          (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) (i + 1)) =
            metricProjection C h_problem.feasible_nonempty h_problem.feasible_closed
              h_problem.feasible_convex ((xki : E) - t k • stageDir) := by
        -- Alias the current stage before rewriting the successor recursion.
        simpa [ii, xki, stageDir] using
          (incremental_projected_subgradient_method_inner_succ
            C h_problem.feasible_nonempty h_problem.feasible_closed h_problem.feasible_convex
            t g x0 k (i := i) hi_lt)
      have hxk_proj :
          (metricProjection C h_problem.feasible_nonempty h_problem.feasible_closed
            h_problem.feasible_convex ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) : E) = ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) := by
        -- The outer iterate is feasible, so it is fixed by the projection.
        simpa [projectionPoint] using
          projectionPoint_eq_self_of_mem C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).property
      have hdist :
          ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) (i + 1)) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ ≤
            ‖(((xki : E) - t k • stageDir) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := by
        -- Compare the next inner stage to the projection of the base outer iterate.
        simpa [hxki1, hxk_proj, dist_eq_norm] using
          LipschitzWith.dist_le_mul
            (metricProjection_nonexpansive C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex)
            ((xki : E) - t k • stageDir) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)
      have htriangle :
          ‖(((xki : E) - t k • stageDir) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ ≤
            ‖((xki : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ + ‖t k • stageDir‖ := by
        have hrewrite :
            (((xki : E) - t k • stageDir) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)) =
              ((xki : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
                  h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)) - t k • stageDir := by
          abel
        -- Separate the inherited drift from the new projected subgradient step.
        rw [hrewrite]
        exact norm_sub_le _ _
      have hstage_norm :
          ‖stageDir‖ ≤ h_incremental.L := by
        have hstrong :
            toDualMap ℝ E stageDir ∈ strongDualSubdifferential (fi ii) (xki : E) := by
          simpa [ii, xki, stageDir] using h_subgrad k ii
        -- The common subgradient bound controls the current selected component direction.
        simpa [stageDir] using
          h_incremental.norm_le (x := (xki : E)) (g := toDualMap ℝ E stageDir) xki.property
            hstrong
      have hsmul_norm :
          ‖t k • stageDir‖ ≤ t k * h_incremental.L := by
        -- Positivity of the stepsize turns the scaled norm into a simple product bound.
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
        nlinarith
      have hprev :
          ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ ≤ (i : ℝ) * t k * h_incremental.L :=
        ih (Nat.le_of_lt hi_lt)
      calc
        ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) (i + 1)) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ ≤
            ‖(((xki : E) - t k • stageDir) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := hdist
        _ ≤ ‖((xki : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ + ‖t k • stageDir‖ := htriangle
        _ ≤ ‖((xki : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ + t k * h_incremental.L := by
          simpa [add_comm] using add_le_add_left hsmul_norm ‖((xki : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖
        _ ≤ (i : ℝ) * t k * h_incremental.L + t k * h_incremental.L := by
          simpa [add_comm] using add_le_add_right hprev (t k * h_incremental.L)
        _ = ((i + 1 : ℕ) : ℝ) * t k * h_incremental.L := by
          rw [Nat.cast_add, Nat.cast_one]
          ring

/-- Any strong-dual component subgradient yields the lower directional
derivative bound `-L * ‖d‖ ≤ f'(x; d)` at feasible points. -/
lemma componentDirectionalDerivative_ge_negMulNorm_of_memStrongDualSubgradient
    (i : Fin m) {x d : E} (hx : x ∈ C) {g : StrongDual ℝ E}
    (hg : g ∈ strongDualSubdifferential (fi i) x) :
    (((-(h_incremental.L * ‖d‖) : ℝ)) : EReal) ≤ directional_derivative (fi i) x d := by
  have hx_int :
      x ∈ interior (finite_domain (fi i)) := by
    rw [finite_domain_eq_effective_domain (h_incremental.proper i).ne_bot]
    -- Feasible points lie in the interior effective domain of each component objective.
    exact componentInteriorEffectiveDomain_of_feasible
      (h_problem := h_problem) (h_incremental := h_incremental) hx i
  have howner : ((g : StrongDual ℝ E) : Module.Dual ℝ E) ∈ subdifferential (fi i) x := by
    -- Read strong-dual subgradient membership through the owner predicate.
    simpa [mem_strongDualSubdifferential] using hg
  have hpair :
      (((g : StrongDual ℝ E) : Module.Dual ℝ E) d : EReal) ≤
        directional_derivative (fi i) x d := by
    -- Every owner subgradient pairing is bounded above by the directional derivative.
    exact subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain
      (h_incremental.convex i) hx_int howner
  have hnorm : ‖g‖ ≤ h_incremental.L :=
    h_incremental.norm_le hx hg
  have habs : |g d| ≤ h_incremental.L * ‖d‖ := by
    calc
      |g d| = ‖g d‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖g‖ * ‖d‖ := by simpa using (ContinuousLinearMap.le_opNorm g d)
      _ ≤ h_incremental.L * ‖d‖ := by gcongr
  have hlower : -(h_incremental.L * ‖d‖) ≤ g d := by
    -- The operator-norm estimate bounds the chosen pairing from below.
    linarith [neg_abs_le (g d), habs]
  exact le_trans (by exact_mod_cast hlower) hpair

/-- The selected stage subgradient gives the same lower directional
derivative bound at the current inner iterate. -/
lemma selectedStageDirectionalDerivative_ge_negMulNorm
    (h_subgrad :
      ∀ k (i : Fin m),
        toDualMap ℝ E (g k (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) i) ∈ strongDualSubdifferential (fi i) (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i))
    (k : ℕ) {i : ℕ} (hi : i < m) :
    (((-(h_incremental.L * ‖(((incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) - ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g k
        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E))‖) : ℝ)) : EReal) ≤
      directional_derivative (fi ⟨i, hi⟩) ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) (((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) - ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E)) := by
  let ii : Fin m := ⟨i, hi⟩
  let xki : C := (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex t g k
      (incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)
  let stageDir : E := g k xki ii
  have hstrong :
      toDualMap ℝ E stageDir ∈ strongDualSubdifferential (fi ii) (xki : E) := by
    -- Specialize the selected subgradient hypothesis to the current stage index.
    simpa [ii, xki, stageDir] using h_subgrad k ii
  exact componentDirectionalDerivative_ge_negMulNorm_of_memStrongDualSubgradient
    (h_problem := h_problem) (h_incremental := h_incremental) ii xki.property hstrong

variable [FiniteDimensional ℝ E]
/-- The component value at the `i`-th inner stage is bounded below by the
same component value at the outer iterate `x^k`, up to the stage drift term. -/
lemma componentGap_compare_toOuterIterate
    (h_subgrad :
      ∀ k (i : Fin m),
        toDualMap ℝ E (g k (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) i) ∈ strongDualSubdifferential (fi i) (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i))
    (k : ℕ) {i : ℕ} (hi : i < m) {xStar : E} :
    (fi ⟨i, hi⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g k
        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal - (fi ⟨i, hi⟩ xStar).toReal ≥
      (fi ⟨i, hi⟩ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi ⟨i, hi⟩ xStar).toReal -
        h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := by
  let ii : Fin m := ⟨i, hi⟩
  have hLip :
      LipschitzOnWith (Real.toNNReal h_incremental.L) (fun z ↦ (fi ii z).toReal) C := by
    -- The bounded-subgradient hypothesis makes each component objective Lipschitz on `C`.
    refine lipschitzOnWith_toReal_of_subdifferential_norm_le_on
        (f := fi ii) (X := C) (L := Real.toNNReal h_incremental.L)
        (fun z _ ↦ (h_incremental.proper ii).ne_bot z) (h_incremental.convex ii) ?_ ?_
    · intro z hz
      exact componentInteriorEffectiveDomain_of_feasible
        (h_problem := h_problem) (h_incremental := h_incremental) hz ii
    · intro z gz hz hgz
      simpa [Real.toNNReal_of_nonneg h_incremental.L_pos.le] using
        (h_incremental.norm_le (i := ii) hz hgz)
  have hvalueDiff :
      (fi ii (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi ii (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal ≤
        h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := by
    have habs :
        |(fi ii (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi ii (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal| ≤
          (Real.toNNReal h_incremental.L : ℝ) * dist ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) := by
      exact abs_toReal_sub_le_mul_dist_of_lipschitzOnWith
        (f := fi ii) hLip ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).property ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).property
    have hle :
        (fi ii (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi ii (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal ≤
          |(fi ii (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi ii (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal| :=
      le_abs_self _
    exact le_trans hle (by
      simpa [Real.toNNReal_of_nonneg h_incremental.L_pos.le, dist_eq_norm, norm_sub_rev] using
        habs)
  -- Keep the comparison-point term fixed and isolate the controllable stage drift.
  linarith

/-- With proper convex components and a common subgradient norm bound, every outer step of the incremental projected
subgradient method with positive stepsizes satisfies the fundamental inequality
`‖x^{k+1} - xStar‖^2 ≤ ‖x^k - xStar‖^2 - 2 t_k (f(x^k) - fOpt) + t_k^2 m^2 L^2`
for each optimal point `xStar ∈ XStar`, where `f = ∑ i, f_i` and `L = h_incremental.L`. -/
theorem incremental_projected_subgradient_method_fundamental_inequality
    (h_subgrad :
      ∀ k (i : Fin m),
        toDualMap ℝ E (g k (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) i) ∈ strongDualSubdifferential (fi i) (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i))
    (h_stepsize_pos : ∀ n, 0 < t n)
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 (k + 1)) - xStar‖ ^ (2 : ℕ) ≤
      ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) - xStar‖ ^ (2 : ℕ) -
        2 * t k * ((finite_sum_objective fi (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - fOpt) +
          (t k) ^ (2 : ℕ) * (m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ) := by
  have hxStar_data : xStar ∈ C ∧ IsMinOn (finite_sum_objective fi) C xStar := by
    -- Optimal-set membership provides the feasible comparison point used throughout the proof.
    simpa [h_problem.optimal_set_eq] using hxStar
  have hcum :
      ∀ {j : ℕ}, j ≤ m →
        ‖(incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) j) - xStar‖ ^ (2 : ℕ) ≤
          ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) - xStar‖ ^ (2 : ℕ) -
            2 * t k *
              Finset.sum (Finset.range j) (fun r ↦
                if hr : r < m then
                  (fi ⟨r, hr⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                      h_problem.feasible_closed h_problem.feasible_convex t g k
                      (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) r)).toReal - (fi ⟨r, hr⟩ xStar).toReal
                else 0) +
              (t k) ^ (2 : ℕ) * (j : ℝ) * h_incremental.L ^ (2 : ℕ) := by
    intro j hj
    induction j with
    | zero =>
        -- At stage `0` no inner update has been performed, so the cumulative bound is exact.
        rw [incremental_projected_subgradient_method_inner_zero]
        simp
    | succ j ih =>
        have hj_lt : j < m := Nat.lt_of_succ_le hj
        have hstep :=
          incrementalInnerStage_sqdistStep
            (h_problem := h_problem) (h_incremental := h_incremental)
            (g := g) (t := t) (x0 := x0) h_subgrad h_stepsize_pos
            (k := k) (i := j) hj_lt (xStar := xStar) hxStar_data.1
        have hprev := ih (Nat.le_of_lt hj_lt)
        have hsum :
            Finset.sum (Finset.range (j + 1)) (fun r ↦
                if hr : r < m then
                  (fi ⟨r, hr⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                      h_problem.feasible_closed h_problem.feasible_convex t g k
                      (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) r)).toReal - (fi ⟨r, hr⟩ xStar).toReal
                else 0) =
              Finset.sum (Finset.range j) (fun r ↦
                  if hr : r < m then
                    (fi ⟨r, hr⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                        h_problem.feasible_closed h_problem.feasible_convex t g k
                        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) r)).toReal - (fi ⟨r, hr⟩ xStar).toReal
                  else 0) +
                ((fi ⟨j, hj_lt⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                    h_problem.feasible_closed h_problem.feasible_convex t g k
                    (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                      h_problem.feasible_closed h_problem.feasible_convex t g x0 k) j)).toReal - (fi ⟨j, hj_lt⟩ xStar).toReal) := by
          -- The next cumulative sum appends exactly the current component gap.
          rw [Finset.sum_range_succ]
          simp [hj_lt]
        calc
          ‖(incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) (j + 1)) - xStar‖ ^ (2 : ℕ) ≤
              ‖(incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                  h_problem.feasible_closed h_problem.feasible_convex t g k
                  (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                    h_problem.feasible_closed h_problem.feasible_convex t g x0 k) j) - xStar‖ ^ (2 : ℕ) -
                2 * t k * ((fi ⟨j, hj_lt⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                    h_problem.feasible_closed h_problem.feasible_convex t g k
                    (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                      h_problem.feasible_closed h_problem.feasible_convex t g x0 k) j)).toReal - (fi ⟨j, hj_lt⟩ xStar).toReal) +
                  (t k) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ) := hstep
          _ ≤ ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) - xStar‖ ^ (2 : ℕ) -
                2 * t k *
                  (Finset.sum (Finset.range j) (fun r ↦
                      if hr : r < m then
                        (fi ⟨r, hr⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                            h_problem.feasible_closed h_problem.feasible_convex t g k
                            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) r)).toReal - (fi ⟨r, hr⟩ xStar).toReal
                      else 0) +
                    ((fi ⟨j, hj_lt⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                        h_problem.feasible_closed h_problem.feasible_convex t g k
                        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) j)).toReal - (fi ⟨j, hj_lt⟩ xStar).toReal)) +
                  ((t k) ^ (2 : ℕ) * (j : ℝ) * h_incremental.L ^ (2 : ℕ) +
                    (t k) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) := by
            nlinarith [hprev]
          _ = ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) - xStar‖ ^ (2 : ℕ) -
                2 * t k *
                  Finset.sum (Finset.range (j + 1)) (fun r ↦
                    if hr : r < m then
                      (fi ⟨r, hr⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                          h_problem.feasible_closed h_problem.feasible_convex t g k
                          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) r)).toReal - (fi ⟨r, hr⟩ xStar).toReal
                    else 0) +
                  (t k) ^ (2 : ℕ) * ((j + 1 : ℕ) : ℝ) * h_incremental.L ^ (2 : ℕ) := by
            rw [hsum, Nat.cast_add, Nat.cast_one]
            ring
  have hcum_m :
      ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 (k + 1)) - xStar‖ ^ (2 : ℕ) ≤
          ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) - xStar‖ ^ (2 : ℕ) -
          2 * t k *
            Finset.sum (Finset.range m) (fun r ↦
              if hr : r < m then
                (fi ⟨r, hr⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                    h_problem.feasible_closed h_problem.feasible_convex t g k
                    (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                      h_problem.feasible_closed h_problem.feasible_convex t g x0 k) r)).toReal - (fi ⟨r, hr⟩ xStar).toReal
              else 0) +
            (t k) ^ (2 : ℕ) * (m : ℝ) * h_incremental.L ^ (2 : ℕ) := by
    -- The outer iterate `x[k + 1]` is the final inner stage `x[k,m]`.
    simpa [incremental_projected_subgradient_method_succ
      C h_problem.feasible_nonempty h_problem.feasible_closed h_problem.feasible_convex
      t g x0 k] using
      (hcum (j := m) le_rfl)
  have hstageSumEq :
      Finset.sum (Finset.range m) (fun r ↦
          if hr : r < m then
            (fi ⟨r, hr⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g k
                (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                  h_problem.feasible_closed h_problem.feasible_convex t g x0 k) r)).toReal - (fi ⟨r, hr⟩ xStar).toReal
          else 0) =
        Finset.sum Finset.univ (fun i : Fin m ↦ ((fi i (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i.1)).toReal - (fi i xStar).toReal)) := by
    -- Reindex the range sum by `Fin m` so the component objective identities apply directly.
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp
  have hgapSum :
      Finset.sum Finset.univ (fun i : Fin m ↦
        ((fi i (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i.1)).toReal - (fi i xStar).toReal)) ≥
        ((finite_sum_objective fi (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - fOpt) -
          (Finset.sum Finset.univ fun i : Fin m ↦ (i : ℝ)) * t k * h_incremental.L ^ (2 : ℕ) := by
    have hpoint :
        ∀ i : Fin m,
          (fi i (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi i xStar).toReal ≤
            ((fi i (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g k
                (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                  h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i.1)).toReal - (fi i xStar).toReal) +
              (i : ℝ) * t k * h_incremental.L ^ (2 : ℕ) := by
      intro i
      have hcomp :=
        componentGap_compare_toOuterIterate
          (h_problem := h_problem) (h_incremental := h_incremental)
          (g := g) (t := t) (x0 := x0) h_subgrad
          (k := k) (i := i.1) i.2 (xStar := xStar)
      have hdist :=
        incrementalInnerStage_distBase_le
          (h_problem := h_problem) (h_incremental := h_incremental)
          (g := g) (t := t) (x0 := x0) h_subgrad h_stepsize_pos
          (k := k) (i := i.1) (Nat.le_of_lt i.2)
      have hdrift :
          h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i.1) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ ≤
            (i : ℝ) * t k * h_incremental.L ^ (2 : ℕ) := by
        -- The inner-stage drift is at most `i * t_k * L`, so multiplying by `L` gives `i t_k L^2`.
        nlinarith [hdist, h_stepsize_pos k, h_incremental.L_pos]
      linarith
    have hsumPoint :
        Finset.sum Finset.univ (fun i : Fin m ↦ ((fi i (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi i xStar).toReal)) ≤
          Finset.sum Finset.univ (fun i : Fin m ↦
            (((fi i (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g k
                (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                  h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i.1)).toReal - (fi i xStar).toReal) +
              (i : ℝ) * t k * h_incremental.L ^ (2 : ℕ))) := by
      -- Sum the componentwise comparison after inserting the controlled drift term.
      exact Finset.sum_le_sum (fun i _ ↦ hpoint i)
    have houterEq :
        Finset.sum Finset.univ (fun i : Fin m ↦ ((fi i (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi i xStar).toReal)) =
          (finite_sum_objective fi (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - fOpt := by
      have hxStarSum :
          Finset.sum Finset.univ (fun i : Fin m ↦ (fi i xStar).toReal) = fOpt := by
        calc
          Finset.sum Finset.univ (fun i : Fin m ↦ (fi i xStar).toReal) =
              (finite_sum_objective fi xStar).toReal := by
            symm
            exact finiteSumObjective_toReal_eq_sum_componentToReal
              (h_problem := h_problem) (h_incremental := h_incremental)
              (x := xStar) hxStar_data.1
          _ = fOpt := optimal_point_toReal_eq_fOpt h_problem hxStar
      -- Collapse the component sum at `x[k]` and the optimal-point sum at `xStar`.
      rw [Finset.sum_sub_distrib,
        finiteSumObjective_toReal_eq_sum_componentToReal
          (h_problem := h_problem) (h_incremental := h_incremental)
          (x := ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).property,
        hxStarSum]
    have hdriftSum :
        Finset.sum Finset.univ (fun i : Fin m ↦ (i : ℝ) * t k * h_incremental.L ^ (2 : ℕ)) =
          (Finset.sum Finset.univ fun i : Fin m ↦ (i : ℝ)) * t k * h_incremental.L ^ (2 : ℕ) := by
      calc
        Finset.sum Finset.univ (fun i : Fin m ↦ (i : ℝ) * t k * h_incremental.L ^ (2 : ℕ)) =
            Finset.sum Finset.univ (fun i : Fin m ↦ (i : ℝ) * (t k * h_incremental.L ^ (2 : ℕ))) := by
          simp [mul_assoc]
        _ = (Finset.sum Finset.univ fun i : Fin m ↦ (i : ℝ)) * (t k * h_incremental.L ^ (2 : ℕ)) := by
          simpa using
            (Finset.sum_mul (s := Finset.univ)
              (f := fun i : Fin m ↦ (i : ℝ)) (a := t k * h_incremental.L ^ (2 : ℕ))).symm
        _ = (Finset.sum Finset.univ fun i : Fin m ↦ (i : ℝ)) * t k * h_incremental.L ^ (2 : ℕ) := by
          ring
    rw [houterEq, Finset.sum_add_distrib, hdriftSum] at hsumPoint
    linarith
  have hindexSum :
      (2 : ℝ) * (Finset.sum Finset.univ fun i : Fin m ↦ (i : ℝ)) + m = (m : ℝ) ^ (2 : ℕ) := by
    -- The coefficient identity `2 * ∑_{i=0}^{m-1} i + m = m^2` closes the error term.
    have hdoubleNat : 2 * Finset.sum (Finset.range m) (fun i ↦ i) = m * (m - 1) := by
      calc
        2 * Finset.sum (Finset.range m) (fun i ↦ i) = 2 * (m * (m - 1) / 2) := by
          rw [Finset.sum_range_id]
        _ = m * (m - 1) := by
          rw [← Nat.mul_div_assoc 2 (Nat.even_mul_pred_self m).two_dvd]
          simp
    have hsumCast :
        Finset.sum (Finset.range m) (fun i ↦ (i : ℝ)) =
          ((Finset.sum (Finset.range m) fun i ↦ i : ℕ) : ℝ) := by
      norm_num
    have hindexRange :
        (2 : ℝ) * Finset.sum (Finset.range m) (fun i ↦ (i : ℝ)) + m = (m : ℝ) ^ (2 : ℕ) := by
      have hdoubleRange :
          (2 : ℝ) * Finset.sum (Finset.range m) (fun i ↦ (i : ℝ)) =
            ((m * (m - 1) : ℕ) : ℝ) := by
        rw [hsumCast]
        exact_mod_cast hdoubleNat
      calc
        (2 : ℝ) * Finset.sum (Finset.range m) (fun i ↦ (i : ℝ)) + m =
            ((m * (m - 1) : ℕ) : ℝ) + m := by
          rw [hdoubleRange]
        _ = (m : ℝ) ^ (2 : ℕ) := by
          cases m with
          | zero =>
              norm_num
          | succ n =>
              simp [Nat.cast_add, Nat.cast_one]
              ring
    simpa [Fin.sum_univ_eq_sum_range] using hindexRange
  calc
    ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 (k + 1)) - xStar‖ ^ (2 : ℕ) ≤
        ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) - xStar‖ ^ (2 : ℕ) -
          2 * t k * ((finite_sum_objective fi (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - fOpt) +
            (t k) ^ (2 : ℕ) *
              (((2 : ℝ) * (Finset.sum Finset.univ fun i : Fin m ↦ (i : ℝ)) + m) *
                h_incremental.L ^ (2 : ℕ)) := by
      -- Combine the cumulative descent estimate with the objective-gap lower bound on the stage sum.
      rw [hstageSumEq] at hcum_m
      nlinarith [hcum_m, hgapSum, h_stepsize_pos k, h_incremental.L_pos]
    _ = ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) - xStar‖ ^ (2 : ℕ) -
          2 * t k * ((finite_sum_objective fi (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - fOpt) +
            (t k) ^ (2 : ℕ) * (m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ) := by
      rw [hindexSum]
      ring

end

end

namespace IncrementalProjectedSubgradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {m : ℕ}
variable {fi : Fin m → E → EReal} {C XStar : Set E} {fOpt Θ : ℝ}
variable [h_problem : IsConstrainedConvexProblem (finite_sum_objective fi) C XStar fOpt]
variable (h_incremental : IncrementalProjectedSubgradientAssumptions fi C)
variable (g : ℕ → C → Fin m → E) (t : ℕ → ℝ) (x0 : C)

include h_problem h_incremental

/-- The convex secant inequality and the selected stage subgradient bound the extended-real
inner-stage component value minus the norm drift by the outer-iterate value. -/
private lemma stage_value_sub_drift_le
    (h_subgrad :
      ∀ k (i : Fin m),
        let outer := incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k
        let stage := incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k outer i
        toDualMap ℝ E (g k stage i) ∈ strongDualSubdifferential (fi i) stage)
    (k : ℕ) {i : ℕ} (hi : i < m) :
    fi ⟨i, hi⟩ ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g k
        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) +
        (((-(h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖) : ℝ)) : EReal) ≤
      fi ⟨i, hi⟩ ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) := by
  let ii : Fin m := ⟨i, hi⟩
  let xki : C := (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex t g k
      (incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)
  have hxki_int : (xki : E) ∈ interior (effective_domain (fi ii)) := by
    -- The stage-point secant inequality applies because every inner iterate stays feasible.
    exact componentInteriorEffectiveDomain_of_feasible
      (h_problem := h_problem) (h_incremental := h_incremental) xki.property ii
  have hxk_dom : ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) ∈ effective_domain (fi ii) := by
    -- The comparison outer iterate is feasible as well, so its component value is finite.
    exact componentEffectiveDomain_of_feasible
      (h_problem := h_problem) (h_incremental := h_incremental) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).property ii
  have hsecant :
      fi ii ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) ≥
        fi ii (xki : E) +
          directional_derivative (fi ii) (xki : E) (((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) - (xki : E)) := by
    -- Apply the secant inequality at the current inner stage.
    exact value_ge_value_add_directional_derivative_of_mem_effective_domain
      (fi ii) (xki : E) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) (h_incremental.convex ii)
      (fun z ↦ (h_incremental.proper ii).ne_bot z) hxki_int hxk_dom
  have hdir :
      (((-(h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖) : ℝ)) : EReal) ≤
        directional_derivative (fi ii) (xki : E) (((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) - (xki : E)) := by
    -- The selected stage subgradient bounds the directional derivative from below by `-L‖d‖`.
    simpa [ii, xki, norm_sub_rev] using
      (selectedStageDirectionalDerivative_ge_negMulNorm
        (h_problem := h_problem) (h_incremental := h_incremental)
        (g := g) (t := t) (x0 := x0) h_subgrad (k := k) (i := i) hi)
  -- Add the directional-derivative lower bound to the stage value, then compare against the
  -- secant upper support bound at the outer iterate.
  exact le_trans (by
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_right hdir (fi ii (xki : E)))
    (by simpa [ge_iff_le, ii, xki] using hsecant)

/-- A Lipschitz bound on the feasible set bounds the outer-minus-stage component value
by the Lipschitz constant times the displacement. -/
private lemma outer_sub_stage_le_of_lipschitz
    (k : ℕ) {i : ℕ} (hi : i < m)
    (hLip :
      LipschitzOnWith (Real.toNNReal h_incremental.L)
        (fun z ↦ (fi ⟨i, hi⟩ z).toReal) C) :
    (fi ⟨i, hi⟩ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi ⟨i, hi⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g k
        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal ≤
      h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := by
  have habs :
      |(fi ⟨i, hi⟩ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi ⟨i, hi⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal| ≤
        (Real.toNNReal h_incremental.L : ℝ) * dist ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) := by
    -- The feasible-set Lipschitz estimate controls the outer/stage component-value difference.
    exact abs_toReal_sub_le_mul_dist_of_lipschitzOnWith
      (f := fi ⟨i, hi⟩) hLip ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).property ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).property
  have hle :
      (fi ⟨i, hi⟩ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi ⟨i, hi⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal ≤
        |(fi ⟨i, hi⟩ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi ⟨i, hi⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal| :=
    le_abs_self _
  -- Rewrite the metric estimate into the norm form used in the stage-gap arithmetic.
  exact le_trans hle (by
    simpa [Real.toNNReal_of_nonneg h_incremental.L_pos.le, dist_eq_norm, norm_sub_rev] using
      habs)

/-- A feasible-set Lipschitz bound controls the inner-stage gap from below by the
outer-iterate gap minus the norm drift, for any comparison point. -/
private lemma stage_gap_ge_of_lipschitz
    (k : ℕ) {i : ℕ} (hi : i < m) {xStar : E}
    (hLip :
      LipschitzOnWith (Real.toNNReal h_incremental.L)
        (fun z ↦ (fi ⟨i, hi⟩ z).toReal) C) :
    (fi ⟨i, hi⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g k
        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal - (fi ⟨i, hi⟩ xStar).toReal ≥
      (fi ⟨i, hi⟩ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi ⟨i, hi⟩ xStar).toReal -
        h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := by
  have hvalueDiff :
      (fi ⟨i, hi⟩ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi ⟨i, hi⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal ≤
        h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := by
    -- Reuse the direct outer/stage value-difference bound supplied by feasible-set Lipschitzness.
    exact outer_sub_stage_le_of_lipschitz
      (h_problem := h_problem) (h_incremental := h_incremental)
      (g := g) (t := t) (x0 := x0) (k := k) (i := i) hi hLip
  -- Keep the comparison point `xStar` fixed and isolate the controllable Lipschitz drift.
  linarith

/-- Finiteness at feasible iterates turns the extended-real stage secant estimate into a
real-valued bound on the inner-stage component value minus the norm drift. -/
private lemma stage_toReal_sub_drift_le
    (h_subgrad :
      ∀ k (i : Fin m),
        let outer := incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k
        let stage := incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k outer i
        toDualMap ℝ E (g k stage i) ∈ strongDualSubdifferential (fi i) stage)
    (k : ℕ) {i : ℕ} (hi : i < m) :
    (fi ⟨i, hi⟩ ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g k
        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E)).toReal -
        h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ ≤
      (fi ⟨i, hi⟩ ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)).toReal := by
  let ii : Fin m := ⟨i, hi⟩
  let drift : ℝ := h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex t g k
      (incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖
  have hxki_ne_top : fi ii ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex t g k
      (incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) ≠ ⊤ := by
    -- The current inner-stage point stays feasible, so its component value is finite above.
    exact componentValue_neTop_of_feasible
      (h_problem := h_problem) (h_incremental := h_incremental) ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).property ii
  have hxki_ne_bot : fi ii ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex t g k
      (incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) ≠ ⊥ := by
    -- Properness rules out `⊥` for every component value.
    exact (h_incremental.proper ii).ne_bot ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g k
        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E)
  have hxk_ne_top : fi ii ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) ≠ ⊤ := by
    -- The outer iterate is feasible as well, so its component value is finite above.
    exact componentValue_neTop_of_feasible
      (h_problem := h_problem) (h_incremental := h_incremental) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).property ii
  have hleft_ne_bot :
      fi ii ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) + (((-drift : ℝ)) : EReal) ≠ ⊥ := by
    -- Adding a finite real drift term preserves the non-`⊥` stage value.
    simpa [EReal.add_ne_bot_iff] using
      (show fi ii ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) ≠ ⊥ ∧ (((-drift : ℝ)) : EReal) ≠ ⊥ from
        ⟨hxki_ne_bot, EReal.coe_ne_bot _⟩)
  have hcompareReal :
      (fi ii ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) + (((-drift : ℝ)) : EReal)).toReal ≤
        (fi ii ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)).toReal := by
    -- Convert the finite extended-real secant comparison to a real inequality.
    exact EReal.toReal_le_toReal
      (stage_value_sub_drift_le
        (h_problem := h_problem) (h_incremental := h_incremental)
        (g := g) (t := t) (x0 := x0) h_subgrad (k := k) (i := i) hi)
      hleft_ne_bot
      hxk_ne_top
  have hleft_toReal :
      (fi ii ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) + (((-drift : ℝ)) : EReal)).toReal =
        (fi ii ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E)).toReal - drift := by
    -- The left-hand side is a sum of finite terms, so `toReal` distributes over it.
    have hneg_drift_toReal : (((( -drift : ℝ)) : EReal)).toReal = -drift := by
      simp
    rw [EReal.toReal_add hxki_ne_top hxki_ne_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _)]
    rw [hneg_drift_toReal]
    ring
  rw [hleft_toReal] at hcompareReal
  simpa [ii, drift] using hcompareReal

/-- A bounded strong-dual subgradient at the outer iterate controls the stage gap from
below by the outer-iterate gap minus the norm drift. -/
private lemma stage_gap_ge_of_outer_subgrad
    (k : ℕ) {i : ℕ} (hi : i < m) {xStar : E}
    {ζ : StrongDual ℝ E}
    (hζ : ζ ∈ strongDualSubdifferential (fi ⟨i, hi⟩) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)) :
    (fi ⟨i, hi⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g k
        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal - (fi ⟨i, hi⟩ xStar).toReal ≥
      (fi ⟨i, hi⟩ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi ⟨i, hi⟩ xStar).toReal -
        h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := by
  let ii : Fin m := ⟨i, hi⟩
  have hxk_int : ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) ∈ interior (effective_domain (fi ii)) := by
    -- The outer iterate is feasible, so the component admits the owner subgradient inequality.
    exact componentInteriorEffectiveDomain_of_feasible
      (h_problem := h_problem) (h_incremental := h_incremental) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).property ii
  have hxk_dom : ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) ∈ effective_domain (fi ii) := interior_subset hxk_int
  have hxki_dom : ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex t g k
      (incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) ∈ effective_domain (fi ii) := by
    -- The current inner-stage point is feasible as well, so its component value is finite.
    exact componentEffectiveDomain_of_feasible
      (h_problem := h_problem) (h_incremental := h_incremental) ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).property ii
  have hζ_owner :
      ((ζ : StrongDual ℝ E) : Module.Dual ℝ E) ∈ subdifferential (fi ii) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) := by
    -- Read the outer-point strong-dual witness back through the owner subdifferential predicate.
    simpa [mem_strongDualSubdifferential] using hζ
  have hsub :
      ((ζ : StrongDual ℝ E) : Module.Dual ℝ E) (((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)) ≤
        (fi ii ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E)).toReal - (fi ii ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)).toReal := by
    -- Evaluate the outer-point subgradient inequality at the inner-stage comparison point.
    exact subgradient_eval_le_toReal_sub (fi ii) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g k
        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E)
      (fun z hz ↦ (h_incremental.proper ii).ne_bot z) hxk_dom hxki_dom hζ_owner
  have hpair_abs :
      |ζ ((((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)))| ≤
        h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := by
    calc
      |ζ ((((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)))| =
          ‖ζ ((((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)))‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖ζ‖ * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := by
          simpa using (ContinuousLinearMap.le_opNorm ζ (((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)))
      _ ≤ h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := by
          gcongr
          exact h_incremental.norm_le (x := ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)) (g := ζ) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).property hζ
  have hpair_lower :
      -(h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖) ≤
        ζ ((((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))) := by
    -- The operator-norm bound gives the needed lower control on the chosen pairing.
    linarith [neg_abs_le (ζ ((((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g k
        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)))), hpair_abs]
  have hvalueDiff :
      (fi ii ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)).toReal - (fi ii ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E)).toReal ≤
        h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := by
    -- Combine the outer-point subgradient inequality with the norm control on its pairing.
    have htmp :
        -(h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖) ≤
          (fi ii ((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E)).toReal - (fi ii ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)).toReal :=
      le_trans hpair_lower hsub
    linarith
  -- Freeze the comparison point `xStar` and rewrite the value difference into the gap form.
  linarith

/-- Existence of a strong-dual subgradient at the outer iterate yields the stage gap
lower bound with the norm drift. -/
private lemma stage_gap_ge_of_exists_subgrad
    (k : ℕ) {i : ℕ} (hi : i < m) {xStar : E}
    (hexists :
      ∃ ζ : StrongDual ℝ E,
        ζ ∈ strongDualSubdifferential (fi ⟨i, hi⟩) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)) :
    (fi ⟨i, hi⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g k
        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal - (fi ⟨i, hi⟩ xStar).toReal ≥
      (fi ⟨i, hi⟩ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi ⟨i, hi⟩ xStar).toReal -
        h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := by
  rcases hexists with ⟨ζ, hζ⟩
  -- Once the outer witness exists, the reverse comparison is exactly the established bridge.
  exact stage_gap_ge_of_outer_subgrad
    (h_problem := h_problem) (h_incremental := h_incremental)
    (g := g) (t := t) (x0 := x0) (k := k) (i := i) hi (xStar := xStar) hζ

/-- Every component has an algebraic subgradient at each feasible outer iterate. -/
private lemma exists_outer_subgrad
    (k : ℕ) {i : ℕ} (hi : i < m) :
    ∃ ζ : Module.Dual ℝ E,
      ζ ∈ subdifferential (fi ⟨i, hi⟩) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) := by
  let ii : Fin m := ⟨i, hi⟩
  have hxk_int : ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) ∈ interior (effective_domain (fi ii)) := by
    -- Feasibility provides the interior-domain hypothesis needed by the algebraic owner theorem.
    exact componentInteriorEffectiveDomain_of_feasible
      (h_problem := h_problem) (h_incremental := h_incremental) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).property ii
  simpa [ii] using!
    subdifferential_nonempty_of_proper_at_interior
      (f := fi ii) (h_incremental.proper ii) (x := ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)) (h_incremental.convex ii) hxk_int

/-- Every proper lower-semicontinuous convex component has a continuous-dual
subgradient at each feasible outer iterate. -/
private lemma exists_outer_strong_subgrad
    (k : ℕ) {i : ℕ} (hi : i < m) :
    ∃ ζ : StrongDual ℝ E,
      ζ ∈ strongDualSubdifferential (fi ⟨i, hi⟩) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) := by
  let ii : Fin m := ⟨i, hi⟩
  have hxk_int : ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E) ∈ interior (effective_domain (fi ii)) := by
    -- The outer iterate is feasible, so the component objective is finite on a whole
    -- neighborhood of `x[k]`.
    exact componentInteriorEffectiveDomain_of_feasible
      (h_problem := h_problem) (h_incremental := h_incremental) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).property ii
  simpa [ii] using
    strongDualSubdifferential_nonempty_of_lsc
      (f := fi ii) (h_incremental.proper ii) (x := ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))
      (h_closed := h_incremental.closed ii)
      (h_convex := h_incremental.convex ii)
      hxk_int

/-- For proper lower-semicontinuous convex components, the stage gap is bounded below
by the outer-iterate gap minus the norm drift. -/
private lemma stage_gap_ge
    (k : ℕ) {i : ℕ} (hi : i < m) {xStar : E} :
    (fi ⟨i, hi⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g k
        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal - (fi ⟨i, hi⟩ xStar).toReal ≥
      (fi ⟨i, hi⟩ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi ⟨i, hi⟩ xStar).toReal -
        h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := by
  have houterStrong :=
    exists_outer_strong_subgrad
      (h_problem := h_problem) (h_incremental := h_incremental)
      (g := g) (t := t) (x0 := x0)
      (k := k) (i := i) hi
  exact stage_gap_ge_of_exists_subgrad
    (h_problem := h_problem) (h_incremental := h_incremental)
    (g := g) (t := t) (x0 := x0) (k := k) (i := i) hi (xStar := xStar) houterStrong

/-- The outer iterate’s component value is at most the inner-stage value plus the
norm drift. -/
private lemma outer_value_le_stage_add_drift
    (k : ℕ) {i : ℕ} (hi : i < m) :
      (fi ⟨i, hi⟩ (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal ≤
      (fi ⟨i, hi⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i)).toReal +
        h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ := by
  have hcompare :=
    stage_gap_ge
      (h_problem := h_problem)
      (h_incremental := h_incremental)
      (g := g) (t := t) (x0 := x0)
      (k := k) (i := i) hi (xStar := ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))
  -- Freeze the comparison point at the outer iterate and rearrange the resulting drift bound.
  linarith

/-- The sum of inner-stage gaps at an optimal comparison point is bounded below by
the outer objective gap minus the index-weighted stage drift. -/
private lemma stage_gap_sum_ge
    (h_subgrad :
      ∀ k (i : Fin m),
        let outer := incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k
        let stage := incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k outer i
        toDualMap ℝ E (g k stage i) ∈ strongDualSubdifferential (fi i) stage)
    (h_stepsize_pos : ∀ n, 0 < t n)
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    Finset.sum Finset.univ (fun i : Fin m ↦
      ((fi i (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k
          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i.1)).toReal - (fi i xStar).toReal)) ≥
      (((finite_sum_objective fi) (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - fOpt) -
        (Finset.sum Finset.univ fun i : Fin m ↦ (i : ℝ)) * t k * h_incremental.L ^ (2 : ℕ) := by
  have hxStar_data : xStar ∈ C ∧ IsMinOn (finite_sum_objective fi) C xStar := by
    -- Optimal-set membership provides the feasible comparison point for the aggregate rewrites.
    simpa [h_problem.optimal_set_eq] using hxStar
  have hpoint :
      ∀ i : Fin m,
        (fi i (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi i xStar).toReal ≤
          ((fi i (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i.1)).toReal - (fi i xStar).toReal) +
            (i : ℝ) * t k * h_incremental.L ^ (2 : ℕ) := by
    intro i
    have hcomp :=
      outer_value_le_stage_add_drift
        (h_problem := h_problem) (h_incremental := h_incremental)
        (g := g) (t := t) (x0 := x0) (k := k) (i := i.1) i.2
    have hgap :
        (fi i (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi i xStar).toReal ≤
          ((fi i (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i.1)).toReal + h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i.1) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖) -
            (fi i xStar).toReal := by
      exact sub_le_sub_right hcomp (fi i xStar).toReal
    have hdist :=
      incrementalInnerStage_distBase_le
        (h_problem := h_problem) (h_incremental := h_incremental)
        (g := g) (t := t) (x0 := x0) h_subgrad h_stepsize_pos
        (k := k) (i := i.1) (Nat.le_of_lt i.2)
    have hdrift :
        h_incremental.L * ‖(((incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i.1) : E) - ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E))‖ ≤
          (i : ℝ) * t k * h_incremental.L ^ (2 : ℕ) := by
      -- The accumulated inner-stage displacement is at most `i * t_k * L`.
      nlinarith [hdist, h_stepsize_pos k, h_incremental.L_pos]
    linarith
  have hsumPoint :
      Finset.sum Finset.univ (fun i : Fin m ↦ ((fi i (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi i xStar).toReal)) ≤
        Finset.sum Finset.univ (fun i : Fin m ↦
          (((fi i (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i.1)).toReal - (fi i xStar).toReal) +
            (i : ℝ) * t k * h_incremental.L ^ (2 : ℕ))) := by
    -- Sum the componentwise reverse comparison after inserting the controlled drift term.
    exact Finset.sum_le_sum (fun i _ ↦ hpoint i)
  have houterEq :
      Finset.sum Finset.univ (fun i : Fin m ↦ ((fi i (incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - (fi i xStar).toReal)) =
        ((finite_sum_objective fi) (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - fOpt := by
    have hxStarSum :
        Finset.sum Finset.univ (fun i : Fin m ↦ (fi i xStar).toReal) = fOpt := by
      calc
        Finset.sum Finset.univ (fun i : Fin m ↦ (fi i xStar).toReal) =
            ((finite_sum_objective fi) xStar).toReal := by
              symm
              exact finiteSumObjective_toReal_eq_sum_componentToReal
                (h_problem := h_problem) (h_incremental := h_incremental)
                (x := xStar) hxStar_data.1
        _ = fOpt := optimal_point_toReal_eq_fOpt h_problem hxStar
    -- Collapse the outer-iterate component sum and the optimal-point component sum.
    rw [Finset.sum_sub_distrib,
      finiteSumObjective_toReal_eq_sum_componentToReal
        (h_problem := h_problem) (h_incremental := h_incremental)
        (x := ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) : E)) ((incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).property,
      hxStarSum]
  have hdriftSum :
      Finset.sum Finset.univ (fun i : Fin m ↦ (i : ℝ) * t k * h_incremental.L ^ (2 : ℕ)) =
        (Finset.sum Finset.univ fun i : Fin m ↦ (i : ℝ)) * t k * h_incremental.L ^ (2 : ℕ) := by
    -- Pull the common `t_k L^2` factor out of the finite index sum.
    calc
      Finset.sum Finset.univ (fun i : Fin m ↦ (i : ℝ) * t k * h_incremental.L ^ (2 : ℕ)) =
          Finset.sum Finset.univ (fun i : Fin m ↦ (i : ℝ) * (t k * h_incremental.L ^ (2 : ℕ))) := by
            simp [mul_assoc]
      _ = (Finset.sum Finset.univ fun i : Fin m ↦ (i : ℝ)) * (t k * h_incremental.L ^ (2 : ℕ)) := by
            simpa using
              (Finset.sum_mul (s := Finset.univ)
                (f := fun i : Fin m ↦ (i : ℝ)) (a := t k * h_incremental.L ^ (2 : ℕ))).symm
      _ = (Finset.sum Finset.univ fun i : Fin m ↦ (i : ℝ)) * t k * h_incremental.L ^ (2 : ℕ) := by
            ring
  rw [houterEq, Finset.sum_add_distrib, hdriftSum] at hsumPoint
  linarith

/-- One full cycle of projected subgradient steps for proper lower-semicontinuous
convex components decreases squared distance to an optimum by at least twice the
stepsize times the objective gap, up to the error `t_k² m² L²`. -/
theorem fundamental_inequality
    (h_subgrad :
      ∀ k (i : Fin m),
        let outer := incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k
        let stage := incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g k outer i
        toDualMap ℝ E (g k stage i) ∈ strongDualSubdifferential (fi i) stage)
    (h_stepsize_pos : ∀ n, 0 < t n)
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 (k + 1)) - xStar‖ ^ (2 : ℕ) ≤
      ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) - xStar‖ ^ (2 : ℕ) -
        2 * t k * (((finite_sum_objective fi) (incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - fOpt) +
          (t k) ^ (2 : ℕ) * (m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ) := by
  have hxStar_data : xStar ∈ C ∧ IsMinOn (finite_sum_objective fi) C xStar := by
    -- Optimal-set membership provides the feasible comparison point used throughout the proof.
    simpa [h_problem.optimal_set_eq] using hxStar
  have hcum :
      ∀ {j : ℕ}, j ≤ m →
        ‖(incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g k
            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) j) - xStar‖ ^ (2 : ℕ) ≤
          ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) - xStar‖ ^ (2 : ℕ) -
            2 * t k *
              Finset.sum (Finset.range j) (fun r ↦
                if hr : r < m then
                  (fi ⟨r, hr⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                      h_problem.feasible_closed h_problem.feasible_convex t g k
                      (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) r)).toReal - (fi ⟨r, hr⟩ xStar).toReal
                else 0) +
              (t k) ^ (2 : ℕ) * (j : ℝ) * h_incremental.L ^ (2 : ℕ) := by
    intro j hj
    induction j with
    | zero =>
        -- At stage `0` no inner update has occurred, so the cumulative bound is exact.
        rw [incremental_projected_subgradient_method_inner_zero]
        simp
    | succ j ih =>
        have hj_lt : j < m := Nat.lt_of_succ_le hj
        have hstep :=
          incrementalInnerStage_sqdistStep
            (h_problem := h_problem) (h_incremental := h_incremental)
            (g := g) (t := t) (x0 := x0) h_subgrad h_stepsize_pos
            (k := k) (i := j) hj_lt (xStar := xStar) hxStar_data.1
        have hprev := ih (Nat.le_of_lt hj_lt)
        have hsum :
            Finset.sum (Finset.range (j + 1)) (fun r ↦
                if hr : r < m then
                  (fi ⟨r, hr⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                      h_problem.feasible_closed h_problem.feasible_convex t g k
                      (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) r)).toReal - (fi ⟨r, hr⟩ xStar).toReal
                else 0) =
              Finset.sum (Finset.range j) (fun r ↦
                  if hr : r < m then
                    (fi ⟨r, hr⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                        h_problem.feasible_closed h_problem.feasible_convex t g k
                        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) r)).toReal - (fi ⟨r, hr⟩ xStar).toReal
                  else 0) +
                ((fi ⟨j, hj_lt⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                    h_problem.feasible_closed h_problem.feasible_convex t g k
                    (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                      h_problem.feasible_closed h_problem.feasible_convex t g x0 k) j)).toReal - (fi ⟨j, hj_lt⟩ xStar).toReal) := by
          -- The next cumulative sum appends exactly the current component gap.
          rw [Finset.sum_range_succ]
          simp [hj_lt]
        calc
          ‖(incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) (j + 1)) - xStar‖ ^ (2 : ℕ) ≤
              ‖(incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                  h_problem.feasible_closed h_problem.feasible_convex t g k
                  (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                    h_problem.feasible_closed h_problem.feasible_convex t g x0 k) j) - xStar‖ ^ (2 : ℕ) -
                2 * t k * ((fi ⟨j, hj_lt⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                    h_problem.feasible_closed h_problem.feasible_convex t g k
                    (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                      h_problem.feasible_closed h_problem.feasible_convex t g x0 k) j)).toReal - (fi ⟨j, hj_lt⟩ xStar).toReal) +
                  (t k) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ) := hstep
          _ ≤ ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) - xStar‖ ^ (2 : ℕ) -
                2 * t k *
                  (Finset.sum (Finset.range j) (fun r ↦
                      if hr : r < m then
                        (fi ⟨r, hr⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                            h_problem.feasible_closed h_problem.feasible_convex t g k
                            (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) r)).toReal - (fi ⟨r, hr⟩ xStar).toReal
                      else 0) +
                    ((fi ⟨j, hj_lt⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                        h_problem.feasible_closed h_problem.feasible_convex t g k
                        (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                          h_problem.feasible_closed h_problem.feasible_convex t g x0 k) j)).toReal - (fi ⟨j, hj_lt⟩ xStar).toReal)) +
                  ((t k) ^ (2 : ℕ) * (j : ℝ) * h_incremental.L ^ (2 : ℕ) +
                    (t k) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ)) := by
              nlinarith [hprev]
          _ = ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) - xStar‖ ^ (2 : ℕ) -
                2 * t k *
                  Finset.sum (Finset.range (j + 1)) (fun r ↦
                    if hr : r < m then
                      (fi ⟨r, hr⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                          h_problem.feasible_closed h_problem.feasible_convex t g k
                          (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) r)).toReal - (fi ⟨r, hr⟩ xStar).toReal
                    else 0) +
                  (t k) ^ (2 : ℕ) * ((j + 1 : ℕ) : ℝ) * h_incremental.L ^ (2 : ℕ) := by
              rw [hsum, Nat.cast_add, Nat.cast_one]
              ring
  have hcum_m :
      ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex t g x0 (k + 1)) - xStar‖ ^ (2 : ℕ) ≤
          ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k) - xStar‖ ^ (2 : ℕ) -
          2 * t k *
            Finset.sum (Finset.range m) (fun r ↦
              if hr : r < m then
                (fi ⟨r, hr⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                    h_problem.feasible_closed h_problem.feasible_convex t g k
                    (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                      h_problem.feasible_closed h_problem.feasible_convex t g x0 k) r)).toReal - (fi ⟨r, hr⟩ xStar).toReal
              else 0) +
            (t k) ^ (2 : ℕ) * (m : ℝ) * h_incremental.L ^ (2 : ℕ) := by
    -- The outer iterate `x[k + 1]` is the final inner stage `x[k,m]`.
    simpa [incremental_projected_subgradient_method_succ
      C h_problem.feasible_nonempty h_problem.feasible_closed h_problem.feasible_convex
      t g x0 k] using
      (hcum (j := m) le_rfl)
  have hstageSumEq :
      Finset.sum (Finset.range m) (fun r ↦
          if hr : r < m then
            (fi ⟨r, hr⟩ (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g k
                (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                  h_problem.feasible_closed h_problem.feasible_convex t g x0 k) r)).toReal - (fi ⟨r, hr⟩ xStar).toReal
          else 0) =
        Finset.sum Finset.univ
          (fun i : Fin m ↦ ((fi i (incremental_projected_subgradient_inner_iterate C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g k
              (incremental_projected_subgradient_method C h_problem.feasible_nonempty
                h_problem.feasible_closed h_problem.feasible_convex t g x0 k) i.1)).toReal - (fi i xStar).toReal)) := by
    -- Reindex the range sum by `Fin m` so the aggregate-value identities apply directly.
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp
  have hgapSum :=
    stage_gap_sum_ge
      (h_problem := h_problem) (h_incremental := h_incremental)
      (g := g) (t := t) (x0 := x0) h_subgrad h_stepsize_pos hxStar k
  have hindexSum :
      (2 : ℝ) * (Finset.sum Finset.univ fun i : Fin m ↦ (i : ℝ)) + m = (m : ℝ) ^ (2 : ℕ) := by
    -- The textbook coefficient identity `2 * ∑_{i=0}^{m-1} i + m = m^2` closes the error term.
    have hdoubleNat : 2 * Finset.sum (Finset.range m) (fun i ↦ i) = m * (m - 1) := by
      calc
        2 * Finset.sum (Finset.range m) (fun i ↦ i) = 2 * (m * (m - 1) / 2) := by
          rw [Finset.sum_range_id]
        _ = m * (m - 1) := by
          rw [← Nat.mul_div_assoc 2 (Nat.even_mul_pred_self m).two_dvd]
          simp
    have hsumCast :
        Finset.sum (Finset.range m) (fun i ↦ (i : ℝ)) =
          ((Finset.sum (Finset.range m) fun i ↦ i : ℕ) : ℝ) := by
      norm_num
    have hindexRange :
        (2 : ℝ) * Finset.sum (Finset.range m) (fun i ↦ (i : ℝ)) + m = (m : ℝ) ^ (2 : ℕ) := by
      have hdoubleRange :
          (2 : ℝ) * Finset.sum (Finset.range m) (fun i ↦ (i : ℝ)) =
            ((m * (m - 1) : ℕ) : ℝ) := by
        rw [hsumCast]
        exact_mod_cast hdoubleNat
      calc
        (2 : ℝ) * Finset.sum (Finset.range m) (fun i ↦ (i : ℝ)) + m =
            ((m * (m - 1) : ℕ) : ℝ) + m := by
              rw [hdoubleRange]
        _ = (m : ℝ) ^ (2 : ℕ) := by
              cases m with
              | zero =>
                  norm_num
              | succ n =>
                  simp [Nat.cast_add, Nat.cast_one]
                  ring
    simpa [Fin.sum_univ_eq_sum_range] using hindexRange
  calc
    ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 (k + 1)) - xStar‖ ^ (2 : ℕ) ≤
        ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex t g x0 k) - xStar‖ ^ (2 : ℕ) -
          2 * t k * (((finite_sum_objective fi) (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - fOpt) +
            (t k) ^ (2 : ℕ) *
              (((2 : ℝ) * (Finset.sum Finset.univ fun i : Fin m ↦ (i : ℝ)) + m) *
                h_incremental.L ^ (2 : ℕ)) := by
      -- Combine the cumulative descent estimate with the aggregate stage-gap lower bound.
      rw [hstageSumEq] at hcum_m
      nlinarith [hcum_m, hgapSum, h_stepsize_pos k, h_incremental.L_pos]
    _ = ‖(incremental_projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex t g x0 k) - xStar‖ ^ (2 : ℕ) -
          2 * t k * (((finite_sum_objective fi) (incremental_projected_subgradient_method C h_problem.feasible_nonempty
              h_problem.feasible_closed h_problem.feasible_convex t g x0 k)).toReal - fOpt) +
            (t k) ^ (2 : ℕ) * (m : ℝ) ^ (2 : ℕ) * h_incremental.L ^ (2 : ℕ) := by
      rw [hindexSum]
      ring

end IncrementalProjectedSubgradient
