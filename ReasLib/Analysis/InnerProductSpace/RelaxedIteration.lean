/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.RelaxedIteration
public import ReasLib.Analysis.InnerProductSpace.Fejer
public import ReasLib.Analysis.InnerProductSpace.FirmlyQuasinonexpansive
public import ReasLib.Topology.MetricSpace.InfDist
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relaxed iteration of firmly quasinonexpansive maps

The squared distance to a common fixed point drops by at least the squared
residual weighted by λ(2 − λ) at each relaxed step. For parameters in [0, 2]
the iterates are Fejér monotone. The initial squared distance to the common
fixed-point set bounds the accumulated weighted residuals and, for positive
parameters, the corresponding weighted squared increments.

The iterates converge weakly to a common fixed point when every weak
subsequential limit is in that set. Nonempty interior gives norm convergence,
with additional cluster-point hypotheses ensuring that the limit is a common
fixed point. A zero liminf of distances to the common fixed-point set also
gives norm convergence to a point in the set.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 5.
-/

public section

open Filter Function Set
open scoped BigOperators Topology

universe u

namespace RelaxedIteration

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a firmly quasinonexpansive family and a nonnegative relaxation parameter, the next
squared distance to a common fixed point is at most the current squared distance minus `λₙ (2 - λₙ) ‖Tₙ xₙ - xₙ‖²`. -/
theorem sq_norm_sub_fixedPoint_succ_le
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H)
    (hT : ∀ n, FirmlyQuasinonexpansive (T n))
    (z : H) (hz : z ∈ ⋂ n, fixedPoints (T n)) (n : ℕ) (hlam : 0 ≤ lam n) :
    ‖relaxedOperatorIteration T lam x0 (n + 1) - z‖ ^ 2 ≤
      ‖relaxedOperatorIteration T lam x0 n - z‖ ^ 2 -
        lam n * (2 - lam n) * ‖T n (relaxedOperatorIteration T lam x0 n) -
          relaxedOperatorIteration T lam x0 n‖ ^ 2 := by
  let xn := relaxedOperatorIteration T lam x0 n
  have hzfix : T n z = z := by
    exact Function.mem_fixedPoints_iff.mp (Set.mem_iInter.mp hz n)
  have hineq :=
    IsFirmlyQuasinonexpansiveOn.norm_sq_relaxation_sub_fixedPoint_le
      (D := Set.univ) (T := fun x : Set.univ ↦ T n x)
      (hT n)
      (lam := lam n) hlam ⟨xn, Set.mem_univ xn⟩ ⟨z, Set.mem_univ z⟩ hzfix
  -- Rewrite the relaxed affine combination back to the recursive iterate.
  rw [succ_eq_affineCombination]
  simpa only [xn] using hineq

/-- For a firmly quasinonexpansive family with nonnegative relaxations, the squared distance
to a common fixed point is bounded by its initial value minus the finite weighted residual sum. -/
theorem sq_norm_sub_le_initial_sub_sum
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H)
    (hT : ∀ n, FirmlyQuasinonexpansive (T n))
    (hlam : ∀ n, 0 ≤ lam n) (z : H) (hz : z ∈ ⋂ n, fixedPoints (T n)) :
    ∀ n : ℕ,
      ‖relaxedOperatorIteration T lam x0 (n + 1) - z‖ ^ 2 ≤
        ‖x0 - z‖ ^ 2 -
          ∑ k ∈ Finset.range (n + 1),
            lam k * (2 - lam k) *
              ‖T k (relaxedOperatorIteration T lam x0 k) -
                relaxedOperatorIteration T lam x0 k‖ ^ 2 := by
  intro n
  induction n with
  | zero =>
      -- Start the telescope with the one-step estimate at index `0`.
      simpa [Finset.sum_range_one] using sq_norm_sub_fixedPoint_succ_le T lam x0 hT z hz 0 (hlam 0)
  | succ n ih =>
      have hstep := sq_norm_sub_fixedPoint_succ_le T lam x0 hT z hz (n + 1) (hlam (n + 1))
      -- Append the new residual term to the finite sum and combine the previous bound.
      rw [Finset.sum_range_succ] at ⊢
      calc
        ‖relaxedOperatorIteration T lam x0 (n + 1 + 1) - z‖ ^ 2
            ≤ ‖relaxedOperatorIteration T lam x0 (n + 1) - z‖ ^ 2 -
                lam (n + 1) * (2 - lam (n + 1)) *
                  ‖T (n + 1) (relaxedOperatorIteration T lam x0 (n + 1)) -
                    relaxedOperatorIteration T lam x0 (n + 1)‖ ^ 2 := hstep
        _ ≤
            (‖x0 - z‖ ^ 2 -
                ∑ x ∈ Finset.range (n + 1),
                  lam x * (2 - lam x) *
                    ‖T x (relaxedOperatorIteration T lam x0 x) -
                      relaxedOperatorIteration T lam x0 x‖ ^ 2) -
              lam (n + 1) * (2 - lam (n + 1)) *
                ‖T (n + 1) (relaxedOperatorIteration T lam x0 (n + 1)) -
                  relaxedOperatorIteration T lam x0 (n + 1)‖ ^ 2 := by
              exact sub_le_sub_right ih _
        _ = ‖x0 - z‖ ^ 2 -
              (∑ x ∈ Finset.range (n + 1),
                lam x * (2 - lam x) *
                  ‖T x (relaxedOperatorIteration T lam x0 x) -
                    relaxedOperatorIteration T lam x0 x‖ ^ 2 +
                lam (n + 1) * (2 - lam (n + 1)) *
                  ‖T (n + 1) (relaxedOperatorIteration T lam x0 (n + 1)) -
                    relaxedOperatorIteration T lam x0 (n + 1)‖ ^ 2) := by
              ring

/-- For relaxations in `(0, 2]`, the squared increment weighted by `2 / λₙ - 1`
equals the squared residual weighted by `λₙ (2 - λₙ)`. -/
theorem weighted_increment_sq_eq_weighted_residual_sq
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H)
    (hlam : ∀ n, lam n ∈ Ioc (0 : ℝ) 2) (n : ℕ) :
    (2 / lam n - 1) *
        ‖relaxedOperatorIteration T lam x0 (n + 1) - relaxedOperatorIteration T lam x0 n‖ ^ 2 =
      lam n * (2 - lam n) *
        ‖T n (relaxedOperatorIteration T lam x0 n) - relaxedOperatorIteration T lam x0 n‖ ^ 2 := by
  have hlam0 : lam n ≠ 0 := (hlam n).1.ne'
  -- Rewrite the increment as the scaled residual and simplify the scalar coefficient.
  calc
    (2 / lam n - 1) *
        ‖relaxedOperatorIteration T lam x0 (n + 1) - relaxedOperatorIteration T lam x0 n‖ ^ 2
        =
        (2 / lam n - 1) *
          ((lam n) ^ 2 *
            ‖T n (relaxedOperatorIteration T lam x0 n) - relaxedOperatorIteration T lam x0 n‖ ^ 2) := by
          rw [sub_eq_smul_residual, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    _ =
        lam n * (2 - lam n) *
          ‖T n (relaxedOperatorIteration T lam x0 n) - relaxedOperatorIteration T lam x0 n‖ ^ 2 := by
          field_simp [hlam0]

/-- The relaxed iteration of firmly quasinonexpansive maps with relaxations in `[0, 2]`
is Fejér monotone with respect to their common fixed-point set. -/
theorem fejerMonotone
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H)
    (hT : ∀ n, FirmlyQuasinonexpansive (T n))
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 2) :
    IsFejerMonotoneWithRespectTo (relaxedOperatorIteration T lam x0) (⋂ n, fixedPoints (T n)) := by
  intro z hz n
  have hstep :=
    sq_norm_sub_fixedPoint_succ_le
      T lam x0 hT z hz n (hlam n).1
  have hnonneg :
      0 ≤
        lam n * (2 - lam n) *
          ‖T n (relaxedOperatorIteration T lam x0 n) -
            relaxedOperatorIteration T lam x0 n‖ ^ 2 := by
    have hsq : 0 ≤
        ‖T n (relaxedOperatorIteration T lam x0 n) -
          relaxedOperatorIteration T lam x0 n‖ ^ 2 := sq_nonneg _
    exact mul_nonneg (mul_nonneg (hlam n).1 (sub_nonneg.mpr (hlam n).2)) hsq
  have hsq :
      ‖relaxedOperatorIteration T lam x0 (n + 1) - z‖ ^ 2 ≤
        ‖relaxedOperatorIteration T lam x0 n - z‖ ^ 2 := by
    linarith
  simpa only [dist_eq_norm] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For firmly quasinonexpansive maps with relaxations in `[0, 2]`, the squared distance to
their nonempty common fixed-point set is bounded by its initial value minus the finite
weighted residual sum. -/
theorem sq_infDist_succ_le_initial_sub_sum
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H)
    (hT : ∀ n, FirmlyQuasinonexpansive (T n))
    (hC : (⋂ n, fixedPoints (T n)).Nonempty) (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 2) (n : ℕ) :
    Metric.infDist (relaxedOperatorIteration T lam x0 (n + 1)) (⋂ n, fixedPoints (T n)) ^ 2 ≤
      Metric.infDist x0 (⋂ n, fixedPoints (T n)) ^ 2 -
        (∑ k ∈ Finset.range (n + 1),
          lam k * (2 - lam k) * ‖T k (relaxedOperatorIteration T lam x0 k) -
            relaxedOperatorIteration T lam x0 k‖ ^ 2) := by
  let C : Set H := ⋂ n, fixedPoints (T n)
  let xNext := relaxedOperatorIteration T lam x0 (n + 1)
  let s : ℝ :=
    ∑ k ∈ Finset.range (n + 1),
      lam k * (2 - lam k) *
        ‖T k (relaxedOperatorIteration T lam x0 k) - relaxedOperatorIteration T lam x0 k‖ ^ 2
  change Metric.infDist xNext C ^ 2 ≤ Metric.infDist x0 C ^ 2 - s
  have hpointwise : Metric.infDist xNext C ^ 2 + s ≤ ⨅ z : C, dist x0 z ^ 2 := by
    change Metric.infDist xNext C ^ 2 + s ≤ sInf (Set.range (fun z : C ↦ dist x0 z ^ 2))
    apply le_csInf
    · obtain ⟨z, hz⟩ := hC
      exact ⟨_, ⟨⟨z, hz⟩, rfl⟩⟩
    · rintro _ ⟨z, rfl⟩
      have htel : dist xNext (z : H) ^ 2 ≤ dist x0 (z : H) ^ 2 - s := by
        simpa only [dist_eq_norm] using
          sq_norm_sub_le_initial_sub_sum T lam x0 hT (fun k ↦ (hlam k).1) (z : H) z.2 n
      have hleft : Metric.infDist xNext C ^ 2 ≤ dist xNext (z : H) ^ 2 :=
        (sq_le_sq₀ Metric.infDist_nonneg dist_nonneg).mpr (Metric.infDist_le_dist_of_mem z.2)
      linarith only [htel, hleft]
  rw [← Metric.infDist_sq_eq_iInf_dist_sq x0 C hC] at hpointwise
  linarith only [hpointwise]

/-- For firmly quasinonexpansive maps with relaxations in `[0, 2]`, the weighted squared
residual series is bounded by the initial squared distance to their nonempty common fixed-point set. -/
theorem tsum_residual_sq_le_initial_sq_infDist
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H)
    (hT : ∀ n, FirmlyQuasinonexpansive (T n))
    (hC : (⋂ n, fixedPoints (T n)).Nonempty) (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 2) :
    ∑' n : ℕ,
        lam n * (2 - lam n) * ‖T n (relaxedOperatorIteration T lam x0 n) -
          relaxedOperatorIteration T lam x0 n‖ ^ 2 ≤
      Metric.infDist x0 (⋂ n, fixedPoints (T n)) ^ 2 := by
  let C : Set H := ⋂ n, fixedPoints (T n)
  let a : ℕ → ℝ := fun n ↦
    lam n * (2 - lam n) *
      ‖T n (relaxedOperatorIteration T lam x0 n) - relaxedOperatorIteration T lam x0 n‖ ^ 2
  have ha_nonneg : ∀ n, 0 ≤ a n := by
    intro n
    have hsq : 0 ≤
        ‖T n (relaxedOperatorIteration T lam x0 n) - relaxedOperatorIteration T lam x0 n‖ ^ 2 :=
      sq_nonneg _
    exact mul_nonneg (mul_nonneg (hlam n).1 (sub_nonneg.mpr (hlam n).2)) hsq
  have hpartial :
      ∀ N : ℕ, ∑ k ∈ Finset.range N, a k ≤ Metric.infDist x0 C ^ 2 := by
    intro N
    cases N with
    | zero =>
        simpa [a] using (sq_nonneg (Metric.infDist x0 C))
    | succ n =>
        have hbound :=
          sq_infDist_succ_le_initial_sub_sum T lam x0 hT hC hlam n
        have hnonneg :
            0 ≤ Metric.infDist (relaxedOperatorIteration T lam x0 (n + 1)) C ^ 2 := sq_nonneg _
        change Metric.infDist (relaxedOperatorIteration T lam x0 (n + 1)) C ^ 2 ≤
          Metric.infDist x0 C ^ 2 - (∑ k ∈ Finset.range (n + 1), a k) at hbound
        linarith only [hbound, hnonneg]
  exact Real.tsum_le_of_sum_range_le ha_nonneg hpartial

/-- For firmly quasinonexpansive maps with relaxations in `(0, 2]`, the series of squared
increments weighted by `2 / λₙ - 1` is bounded by the initial squared distance to their
nonempty common fixed-point set. -/
theorem tsum_increment_sq_le_initial_sq_infDist
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H)
    (hT : ∀ n, FirmlyQuasinonexpansive (T n))
    (hC : (⋂ n, fixedPoints (T n)).Nonempty) (hlam : ∀ n, lam n ∈ Ioc (0 : ℝ) 2) :
    ∑' n : ℕ,
        (2 / lam n - 1) *
          ‖relaxedOperatorIteration T lam x0 (n + 1) - relaxedOperatorIteration T lam x0 n‖ ^ 2 ≤
      Metric.infDist x0 (⋂ n, fixedPoints (T n)) ^ 2 := by
  have hlam' : ∀ n, lam n ∈ Icc (0 : ℝ) 2 := by
    intro n
    exact ⟨(hlam n).1.le, (hlam n).2⟩
  have hterm :
      (fun n : ℕ ↦
        (2 / lam n - 1) *
          ‖relaxedOperatorIteration T lam x0 (n + 1) - relaxedOperatorIteration T lam x0 n‖ ^ 2) =
      (fun n : ℕ ↦
        lam n * (2 - lam n) *
          ‖T n (relaxedOperatorIteration T lam x0 n) -
            relaxedOperatorIteration T lam x0 n‖ ^ 2) := by
    funext n
    exact weighted_increment_sq_eq_weighted_residual_sq T lam x0 hlam n
  rw [hterm]
  exact tsum_residual_sq_le_initial_sq_infDist T lam x0 hT hC hlam'

variable [CompleteSpace H]

/-- For firmly quasinonexpansive maps on a real Hilbert space with relaxations in `[0, 2]`
and a nonempty common fixed-point set, the relaxed orbit converges weakly to a common
fixed point if every weak subsequential limit is a common fixed point. -/
theorem exists_tendsto_weakly_of_cluster_mem
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H)
    (hT : ∀ n, FirmlyQuasinonexpansive (T n))
    (hC : (⋂ n, fixedPoints (T n)).Nonempty) (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 2)
    (hcluster :
      ∀ z : H,
        HasSubsequenceTendstoTo
            (fun n ↦ toWeakSpace ℝ H (relaxedOperatorIteration T lam x0 n))
            (toWeakSpace ℝ H z) →
          z ∈ ⋂ n, fixedPoints (T n)) :
    ∃ z ∈ ⋂ n, fixedPoints (T n),
      Tendsto (fun n ↦ toWeakSpace ℝ H (relaxedOperatorIteration T lam x0 n)) atTop
        (𝓝 (toWeakSpace ℝ H z)) := by
  have hfejer :=
    fejerMonotone T lam x0 hT hlam
  -- Apply the weak Fejér convergence criterion to the Fejér-monotone relaxed orbit.
  exact IsFejerMonotoneWithRespectTo.exists_tendsto_weakly_of_cluster_mem
    hC (relaxedOperatorIteration T lam x0) hfejer hcluster

/-- The relaxed orbit of firmly quasinonexpansive maps on a real Hilbert space converges
strongly if the relaxations are in `[0, 2]` and the common fixed-point set has nonempty interior. -/
theorem exists_tendsto_of_interior_nonempty
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H)
    (hT : ∀ n, FirmlyQuasinonexpansive (T n))
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 2)
    (hCint : (interior (⋂ n, fixedPoints (T n))).Nonempty) :
    ∃ z : H, Tendsto (relaxedOperatorIteration T lam x0) atTop (𝓝 z) := by
  have hfejer :=
    fejerMonotone T lam x0 hT hlam
  rcases
      _root_.FejerMonotone.exists_tendsto_and_summable_norm_sub_of_interior_nonempty
        (C := ⋂ n, fixedPoints (T n)) (xₙ := relaxedOperatorIteration T lam x0) hfejer hCint
    with ⟨z, hz, -⟩
  exact ⟨z, hz⟩

/-- For firmly quasinonexpansive maps on a real Hilbert space with relaxations in `[0, 2]`
and a common fixed-point set with nonempty interior, the relaxed orbit converges strongly
to a common fixed point if some strong subsequential limit is a common fixed point. -/
theorem exists_tendsto_mem_of_interior_of_cluster_mem
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H)
    (hT : ∀ n, FirmlyQuasinonexpansive (T n))
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 2)
    (hCint : (interior (⋂ n, fixedPoints (T n))).Nonempty)
    (hcluster :
      ∃ z : H,
        HasSubsequenceTendstoTo (relaxedOperatorIteration T lam x0) z ∧
          z ∈ ⋂ n, fixedPoints (T n)) :
    ∃ z ∈ ⋂ n, fixedPoints (T n),
      Tendsto (relaxedOperatorIteration T lam x0) atTop (𝓝 z) := by
  rcases exists_tendsto_of_interior_nonempty T lam x0 hT hlam hCint
    with ⟨w, hw⟩
  rcases hcluster with ⟨z, hzcluster, hzC⟩
  rcases hzcluster.exists_subseq_tendsto with ⟨φ, hφmono, hφtendsto⟩
  have hw_subseq :
      Tendsto ((relaxedOperatorIteration T lam x0) ∘ φ) atTop (𝓝 w) :=
    hw.comp hφmono.tendsto_atTop
  -- A subsequence of a convergent sequence has the same limit, so the cluster point is `w`.
  have hzw : z = w := tendsto_nhds_unique hφtendsto hw_subseq
  exact ⟨w, by simpa [hzw] using hzC, hw⟩

/-- For firmly quasinonexpansive maps on a real Hilbert space with relaxations in `[0, 2]`
and a common fixed-point set with nonempty interior, the relaxed orbit converges strongly
to a common fixed point if every weak subsequential limit is a common fixed point. -/
theorem exists_tendsto_mem_of_interior_of_weak_cluster_mem
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H)
    (hT : ∀ n, FirmlyQuasinonexpansive (T n))
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 2)
    (hCint : (interior (⋂ n, fixedPoints (T n))).Nonempty)
    (hcluster :
      ∀ z : H,
        HasSubsequenceTendstoTo
            (fun n ↦ toWeakSpace ℝ H (relaxedOperatorIteration T lam x0 n))
            (toWeakSpace ℝ H z) →
          z ∈ ⋂ n, fixedPoints (T n)) :
    ∃ z ∈ ⋂ n, fixedPoints (T n),
      Tendsto (relaxedOperatorIteration T lam x0) atTop (𝓝 z) := by
  rcases exists_tendsto_of_interior_nonempty T lam x0 hT hlam hCint
    with ⟨z, hz⟩
  rcases
      exists_tendsto_weakly_of_cluster_mem
        T lam x0 hT
        (by
          rcases hCint with ⟨c, hc⟩
          exact ⟨c, interior_subset hc⟩)
        hlam hcluster
    with ⟨w, hwC, hw⟩
  have hzWeak :
      Tendsto (fun n ↦ toWeakSpace ℝ H (relaxedOperatorIteration T lam x0 n)) atTop
        (𝓝 (toWeakSpace ℝ H z)) := by
    simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using
      ((toWeakSpaceCLM ℝ H).continuous.tendsto z).comp hz
  -- The strong limit and the weak limit coincide after transport to `WeakSpace`.
  have hzw_weak : toWeakSpace ℝ H z = toWeakSpace ℝ H w :=
    tendsto_nhds_unique hzWeak hw
  have hzw : z = w := (toWeakSpace ℝ H).injective hzw_weak
  exact ⟨z, by simpa [hzw] using hwC, hz⟩

/-- For firmly quasinonexpansive maps on a real Hilbert space with relaxations in `[0, 2]`
and a nonempty common fixed-point set, a zero real liminf of the distances to that set
implies strong convergence to a common fixed point. -/
theorem exists_tendsto_mem_of_liminf_infDist_eq_zero
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H)
    (hT : ∀ n, FirmlyQuasinonexpansive (T n))
    (hC : (⋂ n, fixedPoints (T n)).Nonempty) (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 2)
    (hliminf :
      Filter.liminf
          (fun n ↦ Metric.infDist (relaxedOperatorIteration T lam x0 n) (⋂ n, fixedPoints (T n)))
          atTop = 0) :
    ∃ z ∈ ⋂ n, fixedPoints (T n),
      Tendsto (relaxedOperatorIteration T lam x0) atTop (𝓝 z) := by
  let C : Set H := ⋂ n, fixedPoints (T n)
  let x : ℕ → H := relaxedOperatorIteration T lam x0
  have hfejer : IsFejerMonotoneWithRespectTo x C :=
    fejerMonotone T lam x0 hT hlam
  rcases hfejer.infDist_tendsto with ⟨l, hl⟩
  have hliminf_real :
      Filter.liminf (fun n ↦ Metric.infDist (x n) C) atTop = l := by
    simpa [x, C] using hl.liminf_eq
  have hl_zero : l = 0 := by
    change Filter.liminf (fun n ↦ Metric.infDist (x n) C) atTop = 0 at hliminf
    rwa [hliminf_real] at hliminf
  have hzero : Tendsto (fun n ↦ Metric.infDist (x n) C) atTop (𝓝 0) := by
    simpa [hl_zero] using hl
  have hcauchy : CauchySeq x :=
    hfejer.cauchySeq_of_infDist_tendsto_zero hC hzero
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨z, hz⟩
  have hC_closed : IsClosed C :=
    FirmlyQuasinonexpansive.isClosed_iInter_fixedPoints T hT
  have hzC : z ∈ C :=
    Metric.mem_of_tendsto_of_infDist_tendsto_zero hz hzero hC_closed hC
  exact ⟨z, hzC, hz⟩

end RelaxedIteration
