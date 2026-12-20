/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Feasibility.GreedyProjection
public import ReasLib.Optimization.Algorithms.Subgradient.PolyakConvergence
public import ReasLib.Optimization.Problems.MaxDistance

/-!
# Greedy projection as a Polyak subgradient method

For a finite family of closed convex sets with nonempty intersection, projecting onto
a farthest set agrees with a Polyak subgradient step on the maximum distance to the
sets. The step uses the normalized projection residual when that distance is positive
and fixes the iterate when it is zero.

The smallest maximum distance among the first `k + 1` iterates is at most the initial
distance to the common intersection divided by `√(k + 1)`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

public section

universe u

noncomputable section

open Metric
open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {m : ℕ} [Nonempty (Fin m)] {S : Fin m → Set E}
variable (hS_closed : ∀ i, IsClosed (S i)) (hS_convex : ∀ i, Convex ℝ (S i))
variable (hinter : (⋂ i, S i).Nonempty)
variable (i : ℕ → E → Fin m) (x0 : E)

/-- With farthest-set selection, the greedy projection trajectory is a projected
subgradient trajectory on the whole space, using strong-dual subgradients of the
maximum-distance objective and Polyak stepsizes with optimal value zero. -/
theorem greedy_projection_polyak_bridge
    (hgreedy : greedy_projection_method_is_admissible S (set_nonempty_of_nonempty_iInter hinter)
      hS_closed hS_convex i x0) :
    let x := greedy_projection_method S (set_nonempty_of_nonempty_iInter hinter)
      hS_closed hS_convex i x0
    ∃ g : ℕ → Set.univ → E, ∃ t : ℕ → ℝ,
      (∀ k,
        toDualMap ℝ E (g k ⟨x k, Set.mem_univ _⟩) ∈
          strongDualSubdifferential
            (fun y : E ↦ (convex_feasibility_max_distance S y : EReal)) (x k)) ∧
      (∀ k,
        t k = polyak_stepsize
          (fun y : E ↦ (convex_feasibility_max_distance S y : EReal))
          0 (x k) (g k ⟨x k, Set.mem_univ _⟩)) ∧
      projected_subgradient_method Set.univ Set.univ_nonempty isClosed_univ convex_univ g t
        ⟨x0, Set.mem_univ x0⟩ = fun k ↦ ⟨x k, Set.mem_univ _⟩ := by
  intro x
  let g : ℕ → ↥(Set.univ : Set E) → E := fun k (_ : ↥(Set.univ : Set E)) ↦
    selected_projection_direction (S := S) hS_closed hS_convex hinter (x k) (i k (x k))
  let t : ℕ → ℝ := fun k ↦
    polyak_stepsize
      (fun y : E ↦ (convex_feasibility_max_distance S y : EReal))
      0 (x k) (g k ⟨x k, Set.mem_univ _⟩)
  have huniv_proj :
      ∀ y : E,
        (metricProjection Set.univ Set.univ_nonempty isClosed_univ convex_univ y : E) = y := by
    intro y
    simpa [projectionPoint] using
      projectionPoint_eq_self_of_mem Set.univ Set.univ_nonempty isClosed_univ convex_univ
        (Set.mem_univ y)
  refine ⟨g, t, ?_, ?_, ?_⟩
  · intro k
    -- The admissible greedy index is farthest, so its selected direction is a max-objective
    -- subgradient at the current iterate.
    simpa [g] using
      selected_farthest_direction_mem_strongDualSubdifferential_max_distance
        (S := S) (hS_closed := hS_closed) (hS_convex := hS_convex) (hinter := hinter)
        (z := x k) (j := i k (x k))
        (fun l ↦ greedy_projection_method_selected_set_farthest hgreedy k l)
  · intro k
    -- The stepsize sequence was defined to be Polyak's rule at the greedy iterate.
    rfl
  · -- Compare the two recursions step-by-step.
    funext n
    induction n with
    | zero =>
        simp [x, projected_subgradient_method_zero, greedy_projection_method_zero]
    | succ k hk =>
        apply Subtype.ext
        have hk_val :
            ((projected_subgradient_method Set.univ Set.univ_nonempty isClosed_univ convex_univ
              g t ⟨x0, Set.mem_univ x0⟩ k : Set.univ) : E) = x k := by
          simpa using congrArg Subtype.val hk
        change ((projected_subgradient_method Set.univ Set.univ_nonempty isClosed_univ
          convex_univ g t ⟨x0, Set.mem_univ x0⟩ (k + 1) : Set.univ) : E) =
            greedy_projection_method S (set_nonempty_of_nonempty_iInter hinter)
              hS_closed hS_convex i x0 (k + 1)
        rw [projected_subgradient_method_succ, greedy_projection_method_succ, hk_val, huniv_proj]
        let jk : Fin m := i k (x k)
        let p : E :=
          metricProjection (S jk) (set_nonempty_of_nonempty_iInter hinter jk)
            (hS_closed jk) (hS_convex jk) (x k)
        change x k - t k • g k ⟨x k, Set.mem_univ _⟩ = p
        by_cases hzero : infDist (x k) (S jk) = 0
        · -- If the active distance is zero, both updates fix the current iterate.
          have hxk_mem : x k ∈ S jk := by
            exact ((hS_closed jk).mem_iff_infDist_zero (set_nonempty_of_nonempty_iInter hinter jk)).2 hzero
          have hp_eq : p = x k := by
            simpa [p] using
              projectionPoint_eq_self_of_mem (S jk) (set_nonempty_of_nonempty_iInter hinter jk) (hS_closed jk)
                (hS_convex jk) hxk_mem
          simp [g, t, selected_projection_direction, hzero, polyak_stepsize_zero, jk, p, hp_eq]
        · -- When the active distance is positive, the Polyak step exactly cancels the normalized
          -- residual and lands on the selected metric projection.
          have hd_nonneg : 0 ≤ infDist (x k) (S jk) :=
            (Metric.infDist_nonneg : 0 ≤ infDist (x k) (S jk))
          have hdist : infDist (x k) (S jk) = ‖x k - p‖ := by
            simpa [p, dist_eq_norm] using
              infDist_eq_dist_metricProjection
                (S jk) (set_nonempty_of_nonempty_iInter hinter jk) (hS_closed jk) (hS_convex jk) (x k)
          have hg_norm : ‖g k ⟨x k, Set.mem_univ _⟩‖ = 1 := by
            calc
              ‖g k ⟨x k, Set.mem_univ _⟩‖
                  = ‖(infDist (x k) (S jk))⁻¹ • (x k - p)‖ := by
                      simp [g, jk, p, selected_projection_direction, hzero]
              _ = |(infDist (x k) (S jk))⁻¹| * ‖x k - p‖ := by
                    rw [norm_smul, Real.norm_eq_abs]
              _ = (infDist (x k) (S jk))⁻¹ * infDist (x k) (S jk) := by
                    rw [abs_of_nonneg (inv_nonneg.mpr hd_nonneg), hdist]
              _ = 1 := by
                    simpa using inv_mul_cancel₀ hzero
          have hg_ne : g k ⟨x k, Set.mem_univ _⟩ ≠ 0 := by
            intro hg0
            have : ‖g k ⟨x k, Set.mem_univ _⟩‖ = 0 := by
              simpa [hg0]
            rw [hg_norm] at this
            norm_num at this
          have hactive :
              convex_feasibility_max_distance S (x k) = infDist (x k) (S jk) := by
            rw [convex_feasibility_max_distance_apply]
            refine le_antisymm ?_ ?_
            · refine Finset.sup'_le
                (s := (Finset.univ : Finset (Fin m)))
                (H := Finset.univ_nonempty)
                (f := fun l ↦ infDist (x k) (S l)) ?_
              intro l hl
              exact greedy_projection_method_selected_set_farthest hgreedy k l
            · exact Finset.le_sup' (s := (Finset.univ : Finset (Fin m)))
                (f := fun l ↦ infDist (x k) (S l)) (Finset.mem_univ jk)
          have ht_eq' : t k = convex_feasibility_max_distance S (x k) := by
            simp [t, polyak_stepsize_of_ne_zero _ _ _ _ hg_ne, hg_norm]
          have ht_eq : t k = infDist (x k) (S jk) := by
            exact ht_eq'.trans hactive
          rw [ht_eq]
          simp [g, jk, p, selected_projection_direction, hzero, smul_smul]

/-- With farthest-set selection, the best maximum-distance value among the first
`k + 1` greedy iterates is bounded by the initial distance to the common intersection
divided by `Real.sqrt (k + 1)`. -/
theorem greedy_projection_method_best_max_distance_le
    (hgreedy : greedy_projection_method_is_admissible S (set_nonempty_of_nonempty_iInter hinter)
      hS_closed hS_convex i x0)
    (k : ℕ) :
    best_achieved_function_value (convex_feasibility_max_distance S)
      (greedy_projection_method S (set_nonempty_of_nonempty_iInter hinter)
        hS_closed hS_convex i x0) k ≤
      infDist x0 (⋂ j, S j) / Real.sqrt (k + 1) := by
  obtain ⟨g, t, hsubgrad, hpolyak, htraj⟩ :=
    greedy_projection_polyak_bridge
      (S := S) (hS_closed := hS_closed) (hS_convex := hS_convex)
      (hinter := hinter) (i := i) (x0 := x0) hgreedy
  have hsubgrad' :
      ∀ n,
        (toDualMap ℝ E
            (g n
              (projected_subgradient_method Set.univ Set.univ_nonempty isClosed_univ convex_univ
                g t ⟨x0, Set.mem_univ x0⟩ n)) :
          Module.Dual ℝ E) ∈
            subdifferential
              (fun y : E ↦ (convex_feasibility_max_distance S y : EReal))
              ((projected_subgradient_method Set.univ Set.univ_nonempty isClosed_univ convex_univ
                g t ⟨x0, Set.mem_univ x0⟩ n : Set.univ) : E) := by
    intro n
    simpa [htraj, mem_strongDualSubdifferential] using hsubgrad n
  have hpolyak' :
      ∀ n,
        t n =
          polyak_stepsize
            (fun y : E ↦ (convex_feasibility_max_distance S y : EReal))
            0
            ((projected_subgradient_method Set.univ Set.univ_nonempty isClosed_univ convex_univ
              g t ⟨x0, Set.mem_univ x0⟩ n : Set.univ) : E)
            (g n
              (projected_subgradient_method Set.univ Set.univ_nonempty isClosed_univ convex_univ
                g t ⟨x0, Set.mem_univ x0⟩ n)) := by
    intro n
    simpa [htraj] using hpolyak n
  have hrate :=
    ReasLib.Optimization.Algorithms.Subgradient.PolyakConvergence.projected_subgradient_method_best_value_gap_le_of_polyak_stepsize
      (f := fun y : E ↦ (convex_feasibility_max_distance S y : EReal))
      (C := Set.univ) (XStar := ⋂ j, S j) (fOpt := 0)
      (h_problem := convex_feasibility_max_distance_problem_on_univ
        (S := S) hS_closed hS_convex hinter)
      (g := g) (t := t) (x0 := ⟨x0, Set.mem_univ x0⟩)
      (h_norm := convex_feasibility_max_distance_subgradient_norm_bound_on_univ
        (S := S))
      hsubgrad' hpolyak' k
  simpa [htraj, convex_feasibility_max_distance_apply,
    convex_feasibility_max_distance_subgradient_norm_bound_on_univ_L_f (S := S)] using! hrate
