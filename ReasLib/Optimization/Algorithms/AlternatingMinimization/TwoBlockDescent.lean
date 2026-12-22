/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.TwoBlock
public import ReasLib.Optimization.Algorithms.AlternatingMinimization.CompositeStep
public import ReasLib.Analysis.Convex.CompositeObjective
public import ReasLib.Optimization.Algorithms.ProximalGradient.BlockDescent

/-!
# Sufficient decrease in two-block alternating minimization

Each exact block update can be compared with a feasible candidate for
the same slice. The first update also preserves membership in the
effective domain of the separable penalty. Comparing with block
proximal-gradient candidates yields sufficient-decrease bounds for the
half-step and the second update, and hence for a complete sweep.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 14.
-/

public section

open scoped BigOperators BlockUpdate Gradient

universe v

section

variable {Ei : Fin 2 → Type v}
variable {f : ((i : Fin 2) → Ei i) → EReal} {g : (i : Fin 2) → Ei i → EReal}
variable {xk : effective_domain (separableSum g)} {xNext : (i : Fin 2) → Ei i}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, NormedSpace ℝ (Ei i)]

/-- The exact first-block update has composite objective value at most that of any
replacement in block `0` of the starting point. -/
lemma first_block_exact_step_le_candidate
    (hstep : IsAlternatingMinimizationCompositeStep f g xk xNext)
    (xi : Ei 0) :
    let xHalf : (j : Fin 2) → Ei j :=
      alternating_minimization_partial_state xk xNext 0 (xNext 0)
    (f + separableSum g) xHalf ≤
      (f + separableSum g) (Function.update (xk : (j : Fin 2) → Ei j) 0 xi) := by
  intro xHalf
  -- Specialize the exact first-block minimizer at the arbitrary competitor `xi`.
  have hmin :
      f (block_coordinate_update (xk : (j : Fin 2) → Ei j) 0
          (xNext 0 - (xk : (j : Fin 2) → Ei j) 0)) +
          g 0 (xNext 0) ≤
        f (block_coordinate_update (xk : (j : Fin 2) → Ei j) 0
          (xi - (xk : (j : Fin 2) → Ei j) 0)) +
          g 0 xi := by
    simpa only [alternating_minimization_composite_block_objective_apply,
      alternating_minimization_partial_state_zero_eq_update,
      ← block_coordinate_update_eq_update_target] using
      (isMinOn_iff.mp (hstep.block_isMinOn 0)) xi (by simp)
  -- Add the frozen second-block penalty and rewrite both sides back to the full objective.
  have hmin_full :
      f (block_coordinate_update (xk : (j : Fin 2) → Ei j) 0
          (xNext 0 - (xk : (j : Fin 2) → Ei j) 0)) +
          g 0 (xNext 0) +
          ∑ j ∈ Finset.univ.erase 0, g j ((xk : (j : Fin 2) → Ei j) j) ≤
        f (block_coordinate_update (xk : (j : Fin 2) → Ei j) 0
          (xi - (xk : (j : Fin 2) → Ei j) 0)) +
          g 0 xi +
          ∑ j ∈ Finset.univ.erase 0, g j ((xk : (j : Fin 2) → Ei j) j) := by
    simpa [add_assoc, add_left_comm, add_comm] using
      add_le_add_right hmin (∑ j ∈ Finset.univ.erase 0, g j ((xk : (j : Fin 2) → Ei j) j))
  calc
    (f + separableSum g) xHalf =
        (f + separableSum g) (block_coordinate_update (xk : (j : Fin 2) → Ei j) 0
          (xNext 0 - (xk : (j : Fin 2) → Ei j) 0)) := by
          dsimp only [xHalf]
          rw [alternating_minimization_partial_state_zero_eq_update,
            ← block_coordinate_update_eq_update_target]
    _ =
        f (block_coordinate_update (xk : (j : Fin 2) → Ei j) 0
          (xNext 0 - (xk : (j : Fin 2) → Ei j) 0)) +
          g 0 (xNext 0) +
          ∑ j ∈ Finset.univ.erase 0, g j ((xk : (j : Fin 2) → Ei j) j) := by
          rw [block_update_full_objective_split (x := (xk : (j : Fin 2) → Ei j)) (yi := xNext 0)]
    _ ≤
        f (block_coordinate_update (xk : (j : Fin 2) → Ei j) 0
          (xi - (xk : (j : Fin 2) → Ei j) 0)) +
          g 0 xi +
          ∑ j ∈ Finset.univ.erase 0, g j ((xk : (j : Fin 2) → Ei j) j) :=
      hmin_full
    _ = (f + separableSum g) (block_coordinate_update (xk : (j : Fin 2) → Ei j) 0
          (xi - (xk : (j : Fin 2) → Ei j) 0)) := by
          rw [block_update_full_objective_split (x := (xk : (j : Fin 2) → Ei j)) (yi := xi)]
    _ = (f + separableSum g) (Function.update (xk : (j : Fin 2) → Ei j) 0 xi) := by
          rw [block_coordinate_update_eq_update_target]

/-- The exact first-block update stays in the effective domain of the separable penalty. -/
lemma half_step_mem_effective_domain
    (hstep : IsAlternatingMinimizationCompositeStep f g xk xNext) :
    let xHalf : (j : Fin 2) → Ei j :=
      alternating_minimization_partial_state xk xNext 0 (xNext 0)
    xHalf ∈ effective_domain (separableSum g) := by
  intro xHalf
  -- Compare the exact half-step against the original point to show the composite objective
  -- stays finite at `xHalf`.
  have hhalf_le : (f + separableSum g) xHalf ≤ (f + separableSum g) xk := by
    simpa only [Function.update_eq_self, xHalf] using
      first_block_exact_step_le_candidate hstep ((xk : (j : Fin 2) → Ei j) 0)
  have hmodel : IsAlternatingMinimizationCompositeModel f g :=
    hstep.toIsAlternatingMinimizationCompositeModel
  have hxk_int : (xk : (j : Fin 2) → Ei j) ∈ interior (effective_domain f) :=
    hmodel.g_effective_domain_subset_interior_f_effective_domain xk.2
  have hF_xk_ne_top : (f + separableSum g) xk ≠ ⊤ := by
    rw [Pi.add_apply]
    exact
      EReal.add_ne_top
        (mem_effective_domain.mp (interior_subset hxk_int)).ne
        (mem_effective_domain.mp xk.2).ne
  have hF_xHalf_ne_top : (f + separableSum g) xHalf ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt hhalf_le (lt_top_iff_ne_top.mpr hF_xk_ne_top))
  -- If the separable sum were `⊤` at `xHalf`, then the full objective would also be `⊤`.
  have hsum_ne_top : separableSum g xHalf ≠ ⊤ := by
    intro hsum_top
    have hF_top : (f + separableSum g) xHalf = ⊤ := by
      rw [Pi.add_apply, hsum_top]
      exact EReal.add_top_of_ne_bot (hmodel.f_ne_bot xHalf)
    exact hF_xHalf_ne_top hF_top
  exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hsum_ne_top)

/-- The exact second-block update has composite objective value at most that of any
replacement in block `1` of the exact half-step. -/
lemma second_block_exact_step_le_candidate
    (hstep : IsAlternatingMinimizationCompositeStep f g xk xNext)
    (xi : Ei 1) :
    let xHalf : (j : Fin 2) → Ei j :=
      alternating_minimization_partial_state xk xNext 0 (xNext 0)
    (f + separableSum g) xNext ≤ (f + separableSum g) (Function.update xHalf 1 xi) := by
  intro xHalf
  -- Specialize the exact second-block minimizer at the arbitrary competitor `xi`.
  have hmin :
      f (block_coordinate_update xHalf 1 (xNext 1 - xHalf 1)) + g 1 (xNext 1) ≤
        f (block_coordinate_update xHalf 1 (xi - xHalf 1)) + g 1 xi := by
    simpa only [alternating_minimization_composite_block_objective_apply,
      alternating_minimization_partial_state_one_eq_update_half,
      half_step_update_second_eq_next,
      ← block_coordinate_update_eq_update_target] using
      (isMinOn_iff.mp (hstep.block_isMinOn 1)) xi (by simp)
  -- Add the frozen first-block penalty and rewrite back to the full objective.
  have hmin_full :
      f (block_coordinate_update xHalf 1 (xNext 1 - xHalf 1)) +
          g 1 (xNext 1) +
          ∑ j ∈ Finset.univ.erase 1, g j (xHalf j) ≤
        f (block_coordinate_update xHalf 1 (xi - xHalf 1)) +
          g 1 xi +
          ∑ j ∈ Finset.univ.erase 1, g j (xHalf j) := by
    simpa [add_assoc, add_left_comm, add_comm] using
      add_le_add_right hmin (∑ j ∈ Finset.univ.erase 1, g j (xHalf j))
  calc
    (f + separableSum g) xNext = (f + separableSum g) (Function.update xHalf 1 (xNext 1)) := by
      exact congrArg (f + separableSum g)
        (half_step_update_second_eq_next (xk := (xk : (j : Fin 2) → Ei j)) (xNext := xNext)).symm
    _ = (f + separableSum g) (block_coordinate_update xHalf 1 (xNext 1 - xHalf 1)) := by
      rw [← block_coordinate_update_eq_update_target]
    _ =
        f (block_coordinate_update xHalf 1 (xNext 1 - xHalf 1)) +
          g 1 (xNext 1) +
          ∑ j ∈ Finset.univ.erase 1, g j (xHalf j) := by
          rw [block_update_full_objective_split (x := xHalf) (yi := xNext 1)]
    _ ≤
        f (block_coordinate_update xHalf 1 (xi - xHalf 1)) +
          g 1 xi +
          ∑ j ∈ Finset.univ.erase 1, g j (xHalf j) :=
      hmin_full
    _ = (f + separableSum g) (block_coordinate_update xHalf 1 (xi - xHalf 1)) := by
          rw [block_update_full_objective_split (x := xHalf) (yi := xi)]
    _ = (f + separableSum g) (Function.update xHalf 1 xi) := by
          rw [block_coordinate_update_eq_update_target]

end

section

variable {Ei : Fin 2 → Type v}
variable {f : ((i : Fin 2) → Ei i) → EReal} {g : (i : Fin 2) → Ei i → EReal}
variable {xk : effective_domain (separableSum g)} {xNext : (i : Fin 2) → Ei i}
variable {block_gradient : (i : Fin 2) → ((j : Fin 2) → Ei j) → Ei i}
variable {XStar : Set ((i : Fin 2) → Ei i)} {FOpt : ℝ}
variable {Li : (i : Fin 2) → PosReal}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

/-- With a proper first block and the block proximal-gradient model, the objective decrease
from the starting point to the exact half-step is at least the squared norm of the first
block gradient mapping at the starting point divided by twice the first block modulus. -/
theorem alternating_minimization_two_block_half_step_sufficient_decrease
    [ProperSpace (Ei 0)]
    (hstep : IsAlternatingMinimizationCompositeStep f g xk xNext)
    (hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    let xHalf : (j : Fin 2) → Ei j :=
      alternating_minimization_partial_state xk xNext 0 (xNext 0)
    (f + separableSum g) xk - (f + separableSum g) xHalf ≥
      ((((1 : ℝ) / (2 * (Li 0 : ℝ))) *
          ‖hcore.gradient_mapping (Li 0) 0 xk‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  intro xHalf
  let xPg : (j : Fin 2) → Ei j :=
    block_coordinate_update
      (xk : (j : Fin 2) → Ei j)
      0
      (hcore.prox_point (Li 0) 0 xk - (xk : (j : Fin 2) → Ei j) 0)
  let c : EReal :=
    ((((1 : ℝ) / (2 * (Li 0 : ℝ))) *
        ‖hcore.gradient_mapping (Li 0) 0 xk‖ ^ (2 : ℕ) : ℝ) : EReal)
  have hconvex : Convex ℝ (effective_domain f) := by
    intro x hx y hy a b ha hb hab
    simpa using
      hstep.toIsAlternatingMinimizationCompositeModel.f_effective_domain_convex
        hx hy ha hb hab
  -- First compare the exact half-step with the proximal-gradient candidate at block `0`.
  have hcandidate : (f + separableSum g) xHalf ≤ (f + separableSum g) xPg := by
    calc
      (f + separableSum g) xHalf ≤
          (f + separableSum g) (Function.update (xk : (j : Fin 2) → Ei j) 0
            (hcore.prox_point (Li 0) 0 xk)) :=
        first_block_exact_step_le_candidate hstep (hcore.prox_point (Li 0) 0 xk)
      _ = (f + separableSum g) xPg := by
        simp [xPg, block_coordinate_update_eq_update_target]
  -- Then import the one-block sufficient-decrease bound for the prox-gradient candidate.
  have hprox : (f + separableSum g) xk - (f + separableSum g) xPg ≥ c := by
    simpa [xPg, c] using
      IsBlockProximalGradientProblem.block_partial_gradient_sufficient_decrease_of_block_lipschitz
        (hproblem := hcore)
        (hf_effective_domain_convex := hconvex)
        (i := (0 : Fin 2))
        (M := Li 0)
        (h_block_gradient_lipschitz := fun x d hx hxd ↦ by
          simpa using hcore.block_partial_gradient_lipschitz 0 hx hxd)
        xk
  have hxHalf_eff : xHalf ∈ effective_domain (separableSum g) :=
    half_step_mem_effective_domain hstep
  have hxHalf_int : xHalf ∈ interior (effective_domain f) :=
    hcore.mem_interior_effective_domain_of_mem_g_effective_domain hxHalf_eff
  have hF_xHalf_ne_bot : (f + separableSum g) xHalf ≠ ⊥ := by
    rw [Pi.add_apply, EReal.add_ne_bot_iff]
    exact ⟨hcore.f_ne_bot xHalf,
      (separableSum_proper g (hf_proper := hcore.block_g_proper)).ne_bot xHalf⟩
  have hF_xHalf_ne_top : (f + separableSum g) xHalf ≠ ⊤ := by
    rw [Pi.add_apply]
    exact
      EReal.add_ne_top
        (mem_effective_domain.mp (interior_subset hxHalf_int)).ne
        (mem_effective_domain.mp hxHalf_eff).ne
  -- Replace the prox-gradient comparison point by the exact half-step in the additive form.
  have hadd : c + (f + separableSum g) xHalf ≤ (f + separableSum g) xk := by
    calc
      c + (f + separableSum g) xHalf ≤ c + (f + separableSum g) xPg := by
        simpa [add_assoc, add_left_comm, add_comm] using add_le_add_right hcandidate c
      _ ≤ (f + separableSum g) xk := EReal.add_le_of_le_sub hprox
  have hresult : c ≤ (f + separableSum g) xk - (f + separableSum g) xHalf :=
    (EReal.le_sub_iff_add_le (Or.inl hF_xHalf_ne_bot) (Or.inl hF_xHalf_ne_top)).2 hadd
  simpa [c]
    using hresult

/-- With a proper second block and the block proximal-gradient model, the objective decrease
from the exact half-step to the next iterate is at least the squared norm of the second
block gradient mapping at the half-step divided by twice the second block modulus. -/
theorem alternating_minimization_two_block_next_step_sufficient_decrease
    [ProperSpace (Ei 1)]
    (hstep : IsAlternatingMinimizationCompositeStep f g xk xNext)
    (hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    let xHalf : (j : Fin 2) → Ei j :=
      alternating_minimization_partial_state xk xNext 0 (xNext 0)
    (f + separableSum g) xHalf - (f + separableSum g) xNext ≥
      ((((1 : ℝ) / (2 * (Li 1 : ℝ))) *
          ‖hcore.gradient_mapping (Li 1) 1 xHalf‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  intro xHalf
  let xPg : (j : Fin 2) → Ei j :=
    block_coordinate_update xHalf 1 (hcore.prox_point (Li 1) 1 xHalf - xHalf 1)
  let c : EReal :=
    ((((1 : ℝ) / (2 * (Li 1 : ℝ))) *
        ‖hcore.gradient_mapping (Li 1) 1 xHalf‖ ^ (2 : ℕ) : ℝ) : EReal)
  have hconvex : Convex ℝ (effective_domain f) := by
    intro x hx y hy a b ha hb hab
    simpa using
      hstep.toIsAlternatingMinimizationCompositeModel.f_effective_domain_convex
        hx hy ha hb hab
  have hxHalf_eff : xHalf ∈ effective_domain (separableSum g) :=
    half_step_mem_effective_domain hstep
  -- Compare the exact second-block step with the proximal-gradient candidate at `xHalf`.
  have hcandidate : (f + separableSum g) xNext ≤ (f + separableSum g) xPg := by
    calc
      (f + separableSum g) xNext ≤ (f + separableSum g) (Function.update xHalf 1 (hcore.prox_point (Li 1) 1 xHalf)) :=
        second_block_exact_step_le_candidate hstep (hcore.prox_point (Li 1) 1 xHalf)
      _ = (f + separableSum g) xPg := by
        simp [xPg, block_coordinate_update_eq_update_target]
  have hprox : (f + separableSum g) xHalf - (f + separableSum g) xPg ≥ c := by
    simpa [xPg, c] using
      IsBlockProximalGradientProblem.block_partial_gradient_sufficient_decrease_of_block_lipschitz
        (hproblem := hcore)
        (hf_effective_domain_convex := hconvex)
        (i := (1 : Fin 2))
        (M := Li 1)
        (h_block_gradient_lipschitz := fun x d hx hxd ↦ by
          simpa using hcore.block_partial_gradient_lipschitz 1 hx hxd)
        ⟨xHalf, hxHalf_eff⟩
  have hxHalf_int : xHalf ∈ interior (effective_domain f) :=
    hcore.mem_interior_effective_domain_of_mem_g_effective_domain hxHalf_eff
  have hF_xNext_ne_bot : (f + separableSum g) xNext ≠ ⊥ := by
    rw [Pi.add_apply, EReal.add_ne_bot_iff]
    exact ⟨hcore.f_ne_bot xNext,
      (separableSum_proper g (hf_proper := hcore.block_g_proper)).ne_bot xNext⟩
  have hF_xHalf_ne_top : (f + separableSum g) xHalf ≠ ⊤ := by
    rw [Pi.add_apply]
    exact
      EReal.add_ne_top
        (mem_effective_domain.mp (interior_subset hxHalf_int)).ne
        (mem_effective_domain.mp hxHalf_eff).ne
  have hF_xNext_ne_top : (f + separableSum g) xNext ≠ ⊤ := by
    have hnext_le : (f + separableSum g) xNext ≤ (f + separableSum g) xHalf := by
      simpa only [Function.update_eq_self, xHalf] using
        second_block_exact_step_le_candidate hstep (xHalf 1)
    exact ne_of_lt (lt_of_le_of_lt hnext_le (lt_top_iff_ne_top.mpr hF_xHalf_ne_top))
  -- Convert the prox-gradient decrease into the exact-step decrease in additive form.
  have hadd : c + (f + separableSum g) xNext ≤ (f + separableSum g) xHalf := by
    calc
      c + (f + separableSum g) xNext ≤ c + (f + separableSum g) xPg := by
        simpa [add_assoc, add_left_comm, add_comm] using add_le_add_right hcandidate c
      _ ≤ (f + separableSum g) xHalf := EReal.add_le_of_le_sub hprox
  have hresult : c ≤ (f + separableSum g) xHalf - (f + separableSum g) xNext :=
    (EReal.le_sub_iff_add_le (Or.inl hF_xNext_ne_bot) (Or.inl hF_xNext_ne_top)).2 hadd
  simpa [c]
    using hresult

/-- With both blocks proper and the block proximal-gradient model, each stage of a two-block
exact alternating-minimization sweep decreases the objective by at least the squared norm
of the active block gradient mapping at that stage’s starting point divided by twice its modulus. -/
theorem alternating_minimization_two_block_sufficient_decrease
    [ProperSpace (Ei 0)] [ProperSpace (Ei 1)]
    (hstep : IsAlternatingMinimizationCompositeStep f g xk xNext)
    (hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    let xHalf : (j : Fin 2) → Ei j :=
      alternating_minimization_partial_state xk xNext 0 (xNext 0)
    (f + separableSum g) xk - (f + separableSum g) xHalf ≥
        ((((1 : ℝ) / (2 * (Li 0 : ℝ))) *
            ‖hcore.gradient_mapping (Li 0) 0 xk‖ ^ (2 : ℕ) : ℝ) : EReal) ∧
      (f + separableSum g) xHalf - (f + separableSum g) xNext ≥
        ((((1 : ℝ) / (2 * (Li 1 : ℝ))) *
            ‖hcore.gradient_mapping (Li 1) 1 xHalf‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  intro xHalf
  constructor
  · exact alternating_minimization_two_block_half_step_sufficient_decrease hstep hcore
  · exact alternating_minimization_two_block_next_step_sufficient_decrease hstep hcore

end
