/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import ReasLib.Analysis.Convex.SubgradientNormBound
public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.Analysis.MetricSpace.MaxDistance
public import ReasLib.Optimization.Problems.ConstrainedProblem
import Mathlib.Tactic
import ReasLib.Analysis.Convex.Distance
import ReasLib.Analysis.Convex.Subdifferential.Lipschitz
import ReasLib.Topology.Semicontinuity.EReal

/-!
# Maximum distance and convex feasibility

For a finite nonempty family of closed convex sets with a common point, the
maximum of the distances to the sets is a convex objective. Its minimum is
zero, attained precisely on the common intersection.

In a real Hilbert space, the normalized residual from projection onto a
farthest set gives a subgradient, with the zero vector used at distance zero.
Every strong-dual subgradient of the maximum-distance objective has norm at
most one.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

universe u v

noncomputable section

open Metric
open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} {S : ι → Set E}

section

variable [CompleteSpace E]
variable (hS_closed : ∀ i, IsClosed (S i)) (hS_convex : ∀ i, Convex ℝ (S i))
variable (hinter : (⋂ i, S i).Nonempty)

/-- The selected projection direction is zero at distance zero and otherwise is the
normalized residual from the metric projection onto the selected closed convex set. -/
def selected_projection_direction (z : E) (j : ι) : E :=
  if infDist z (S j) = 0 then
    0
  else
    (infDist z (S j))⁻¹ •
      (z -
        metricProjection (S j) (set_nonempty_of_nonempty_iInter hinter j) (hS_closed j) (hS_convex j) z)

/-- The normalized projection residual with its zero branch is a strong-dual subgradient of
the distance to the selected closed convex set. -/
theorem selected_projection_direction_mem_strongDualSubdifferential_infDist
    (z : E) (j : ι) :
    toDualMap ℝ E (selected_projection_direction (S := S) hS_closed hS_convex hinter z j) ∈
      strongDualSubdifferential (fun y : E ↦ (infDist y (S j) : EReal)) z := by
  -- A real-valued branch subgradient is exactly the affine lower-support inequality for `infDist`.
  rw [mem_strongDualSubdifferential, mem_subdifferential, is_subgradient_at_coe_iff]
  by_cases hzero : infDist z (S j) = 0
  · -- At distance zero, the selected direction vanishes and only nonnegativity remains.
    intro y
    simpa [selected_projection_direction, hzero] using
      (Metric.infDist_nonneg : 0 ≤ infDist y (S j))
  · let p : E :=
      metricProjection (S j) (set_nonempty_of_nonempty_iInter hinter j) (hS_closed j) (hS_convex j) z
    let r : E := z - p
    have hd_nonneg : 0 ≤ infDist z (S j) :=
      (Metric.infDist_nonneg : 0 ≤ infDist z (S j))
    have hdist : infDist z (S j) = ‖r‖ := by
      simpa [p, r, dist_eq_norm] using
        infDist_eq_dist_metricProjection
          (S j) (set_nonempty_of_nonempty_iInter hinter j) (hS_closed j) (hS_convex j) z
    intro y
    refine (Metric.le_infDist (set_nonempty_of_nonempty_iInter hinter j)).2 ?_
    intro q hq
    have hproj :
        inner ℝ r (q - p) ≤ 0 := by
      simpa [p, r] using
        inner_sub_metricProjection_le_zero
          (S j) (set_nonempty_of_nonempty_iInter hinter j) (hS_closed j) (hS_convex j) z q hq
    have hsplit : y - z = (y - q) + (q - p) - r := by
      simp [p, r]
    have hinner :
        inner ℝ r (y - z) ≤ ‖r‖ * ‖y - q‖ - ‖r‖ ^ (2 : ℕ) := by
      -- Split the displacement through the projection point and use the projection inequality.
      calc
        inner ℝ r (y - z)
            = inner ℝ r ((y - q) + (q - p) - r) := by
                rw [hsplit]
        _ = inner ℝ r (y - q) + inner ℝ r (q - p) - inner ℝ r r := by
              simp [sub_eq_add_neg, inner_add_right, add_assoc]
        _ ≤ inner ℝ r (y - q) - inner ℝ r r := by
              nlinarith
        _ ≤ ‖r‖ * ‖y - q‖ - ‖r‖ ^ (2 : ℕ) := by
              nlinarith [real_inner_le_norm r (y - q), real_inner_self_eq_norm_sq r]
    have hinv_nonneg : 0 ≤ (infDist z (S j))⁻¹ :=
      inv_nonneg.mpr hd_nonneg
    have hscaled :
        (infDist z (S j))⁻¹ * inner ℝ r (y - z) ≤
          (infDist z (S j))⁻¹ * (‖r‖ * ‖y - q‖ - ‖r‖ ^ (2 : ℕ)) := by
      exact mul_le_mul_of_nonneg_left hinner hinv_nonneg
    have hsel :
        selected_projection_direction (S := S) hS_closed hS_convex hinter z j =
          ((infDist z (S j))⁻¹ : ℝ) • r := by
      simp [selected_projection_direction, hzero, p, r]
    calc
      infDist z (S j) +
          ((toDualMap ℝ E (selected_projection_direction (S := S) hS_closed hS_convex hinter z j))
            (y - z) : ℝ)
          = infDist z (S j) +
              inner ℝ (((infDist z (S j))⁻¹ : ℝ) • r) (y - z) := by
                rw [hsel]
                rfl
      _ = infDist z (S j) + (infDist z (S j))⁻¹ * inner ℝ r (y - z) := by
            rw [real_inner_smul_left]
      _ ≤ infDist z (S j) +
            (infDist z (S j))⁻¹ * (‖r‖ * ‖y - q‖ - ‖r‖ ^ (2 : ℕ)) := by
              linarith
      _ = ‖y - q‖ := by
            have hr_ne : ‖r‖ ≠ 0 := by
              simpa [hdist] using hzero
            rw [hdist, pow_two]
            calc
              ‖r‖ + ‖r‖⁻¹ * (‖r‖ * ‖y - q‖ - ‖r‖ * ‖r‖)
                  = ‖r‖ + (‖r‖⁻¹ * ‖r‖) * ‖y - q‖ - (‖r‖⁻¹ * ‖r‖) * ‖r‖ := by
                      ring
              _ = ‖y - q‖ := by
                    have hmul :
                        ‖r‖⁻¹ * (‖r‖ * ‖y - q‖) = ‖y - q‖ := by
                      rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
                    have hmul_r :
                        ‖r‖⁻¹ * ‖r‖ * ‖r‖ = ‖r‖ := by
                      rw [inv_mul_cancel₀ hr_ne, one_mul]
                    nlinarith
      _ = dist y q := by
            rw [dist_eq_norm]

variable [Fintype ι] [Nonempty ι]

/-- A selected projection direction is a strong-dual subgradient of the maximum-distance
objective whenever the selected set attains the maximum distance. -/
theorem selected_farthest_direction_mem_strongDualSubdifferential_max_distance
    (z : E) (j : ι) (hj : ∀ l : ι, infDist z (S l) ≤ infDist z (S j)) :
    toDualMap ℝ E
      (selected_projection_direction (S := S) hS_closed hS_convex hinter z j) ∈
      strongDualSubdifferential
        (fun y : E ↦ (convex_feasibility_max_distance S y : EReal)) z := by
  -- Lift the active branch directly through the finite-max formula for the objective.
  rw [mem_strongDualSubdifferential, mem_subdifferential, is_subgradient_at_coe_iff]
  have hbranch :
      ∀ y : E,
        infDist y (S j) ≥
          infDist z (S j) +
            (((toDualMap ℝ E
              (selected_projection_direction (S := S) hS_closed hS_convex hinter z j) :
                StrongDual ℝ E) : Module.Dual ℝ E) (y - z) : ℝ) := by
    simpa [mem_strongDualSubdifferential, mem_subdifferential, is_subgradient_at_coe_iff] using
      selected_projection_direction_mem_strongDualSubdifferential_infDist
        (S := S) (hS_closed := hS_closed) (hS_convex := hS_convex) (hinter := hinter) z j
  have hzmax : convex_feasibility_max_distance S z = infDist z (S j) := by
    rw [convex_feasibility_max_distance_apply]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le
        (s := (Finset.univ : Finset ι))
        (H := Finset.univ_nonempty)
        (f := fun l ↦ infDist z (S l)) ?_
      intro l hl
      exact hj l
    · exact Finset.le_sup' (s := (Finset.univ : Finset ι))
        (f := fun l ↦ infDist z (S l)) (Finset.mem_univ j)
  intro y
  have hymax : infDist y (S j) ≤ convex_feasibility_max_distance S y := by
    rw [convex_feasibility_max_distance_apply]
    exact Finset.le_sup' (s := (Finset.univ : Finset ι))
      (f := fun l ↦ infDist y (S l)) (Finset.mem_univ j)
  calc
    convex_feasibility_max_distance S y
        ≥ infDist y (S j) := hymax
    _ ≥ infDist z (S j) +
          (((toDualMap ℝ E
            (selected_projection_direction (S := S) hS_closed hS_convex hinter z j) :
              StrongDual ℝ E) : Module.Dual ℝ E) (y - z) : ℝ) := hbranch y
    _ = convex_feasibility_max_distance S z +
          (((toDualMap ℝ E
            (selected_projection_direction (S := S) hS_closed hS_convex hinter z j) :
              StrongDual ℝ E) : Module.Dual ℝ E) (y - z) : ℝ) := by
          rw [hzmax]

end

variable [Fintype ι] [Nonempty ι]

/-- Every strong-dual subgradient of the maximum-distance objective has norm at most one. -/
theorem norm_one_of_mem_strongDualSubdifferential_max_distance
    {z : E} {g : StrongDual ℝ E}
    (hg : g ∈
      strongDualSubdifferential
        (fun y : E ↦ (convex_feasibility_max_distance S y : EReal)) z) :
    ‖g‖ ≤ 1 := by
  simpa only [NNReal.coe_one] using
    (lipschitzWith_convex_feasibility_max_distance (S := S)).norm_le_of_mem_subdifferentialAt hg

/-- For a finite nonempty family of closed convex sets with a common point, minimizing the
maximum distance over the whole space is a convex problem with optimal value zero and
minimizers exactly the common intersection. -/
theorem convex_feasibility_max_distance_problem_on_univ :
    (∀ i, IsClosed (S i)) →
    (∀ i, Convex ℝ (S i)) →
    (⋂ j, S j).Nonempty →
    IsConstrainedConvexProblem
      (fun y : E ↦ (convex_feasibility_max_distance S y : EReal))
      Set.univ (⋂ j, S j) 0 := by
  intro hclosed hconvex hinter'
  refine
    { ne_bot := fun y ↦ by simp
      effective_domain_nonempty := by
        simpa [effective_domain] using (Set.univ_nonempty : (Set.univ : Set E).Nonempty)
      closed := ?_
      convex := ?_
      feasible_nonempty := Set.univ_nonempty
      feasible_closed := isClosed_univ
      feasible_convex := convex_univ
      feasible_subset_interior_effective_domain := ?_
      optimal_set_eq := ?_
      optimal_set_nonempty := hinter'
      optimal_value_isGLB := ?_ }
  · -- The objective is 1-Lipschitz, hence continuous and lower semicontinuous.
    have hcont : Continuous (convex_feasibility_max_distance S) := by
      exact (lipschitzWith_convex_feasibility_max_distance (S := S)).continuous
    exact continuous_real_isClosed hcont
  · -- Convexity comes from finite sup of the convex distance branches.
    have hconvOn : ConvexOn ℝ Set.univ (convex_feasibility_max_distance S) := by
      let F : ι → E → ℝ := fun j y ↦ infDist y (S j)
      have hsup :
          ConvexOn ℝ Set.univ
            ((Finset.univ : Finset ι).sup' Finset.univ_nonempty F) := by
        refine Finset.sup'_induction
          (s := (Finset.univ : Finset ι))
          (H := Finset.univ_nonempty)
          (f := F)
          (p := fun f : E → ℝ => ConvexOn ℝ Set.univ f)
          (fun f hf g hg ↦ ConvexOn.sup hf hg) ?_
        intro j hj
        exact convexOn_infDist (S j) (hconvex j)
      have hEq :
          ((Finset.univ : Finset ι).sup' Finset.univ_nonempty F) =
            convex_feasibility_max_distance S := by
        funext y
        simp [F, convex_feasibility_max_distance_apply, Finset.sup'_apply]
      simpa [hEq] using hsup
    refine (is_convex_function_iff_convexOn_toReal ?_).2 ?_
    · intro y hy
      simp
    · simpa [effective_domain] using! hconvOn
  · -- The real-valued objective is finite everywhere, so the effective domain is all of `E`.
    intro y hy
    simp [effective_domain]
  · -- Minimizers of the max-distance problem are exactly the points in the intersection.
    ext y
    constructor
    · intro hy
      refine ⟨Set.mem_univ y, ?_⟩
      have hyreal :
          IsMinOn (convex_feasibility_max_distance S) Set.univ y :=
        (isMinOn_convex_feasibility_max_distance_iff_mem_iInter
          (S := S) hclosed hinter').2 hy
      rw [isMinOn_univ_iff] at hyreal ⊢
      intro z
      exact EReal.coe_le_coe (hyreal z)
    · rintro ⟨hyu, hymin⟩
      have hyreal : IsMinOn (convex_feasibility_max_distance S) Set.univ y := by
        rw [isMinOn_univ_iff] at hymin ⊢
        intro z
        exact EReal.coe_le_coe_iff.mp (hymin z)
      exact
        (isMinOn_convex_feasibility_max_distance_iff_mem_iInter
          (S := S) hclosed hinter').1 hyreal
  · -- `0` is a lower bound by nonnegativity, and an intersection point realizes the value `0`.
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases hz with ⟨y, -, rfl⟩
      show (0 : EReal) ≤ (convex_feasibility_max_distance S y : EReal)
      exact_mod_cast convex_feasibility_max_distance_nonneg S y
    · intro b hb
      rcases hinter' with ⟨y, hy⟩
      have hy_image :
          ((0 : ℝ) : EReal) ∈
            (fun z : E ↦ (convex_feasibility_max_distance S z : EReal)) '' Set.univ := by
        refine ⟨y, Set.mem_univ y, ?_⟩
        exact congrArg (fun r : ℝ ↦ (r : EReal))
          (convex_feasibility_max_distance_eq_zero_of_mem_iInter S hy)
      exact hb hy_image

/-- On the whole space, the maximum-distance objective admits a uniform strong-dual
subgradient norm bound with constant one. -/
def convex_feasibility_max_distance_subgradient_norm_bound_on_univ :
    SubgradientNormBoundOn
      (fun y : E ↦ (convex_feasibility_max_distance S y : EReal))
      Set.univ :=
  { L_f := 1
    L_f_pos := zero_lt_one
    norm_le := fun _ hg ↦ norm_one_of_mem_strongDualSubdifferential_max_distance hg }

/-- The packaged uniform subgradient norm bound for maximum distance has constant one. -/
theorem convex_feasibility_max_distance_subgradient_norm_bound_on_univ_L_f :
    (convex_feasibility_max_distance_subgradient_norm_bound_on_univ (S := S)).L_f = 1 := by
  -- The structure field was defined with `L_f := 1`.
  rfl
