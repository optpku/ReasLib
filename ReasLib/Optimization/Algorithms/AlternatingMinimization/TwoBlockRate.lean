/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.TwoBlockConvexRate
public import ReasLib.Optimization.Algorithms.AlternatingMinimization.InactiveBlockSupport
public import ReasLib.Analysis.SpecificLimits.QuadraticRecurrence
public import ReasLib.Analysis.Convex.PartialInfimum
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Objective convergence rate for exact two-block minimization

For a convex two-block composite problem, affine support for the inactive
marginal and smooth upper bounds along segments to an optimizer give a
quadratic recurrence for the objective gap across a full sweep.

If the initial sublevel set lies within radius `R` of each optimizer, the
gap at iteration `k ≥ 2` is bounded by the maximum of a geometric multiple
of the initial gap and `8 * min L1 L2 * R^2 / (k - 1)`, where `L1` and
`L2` are the block smoothness moduli. The convex rate assumptions supply
one radius valid for all iterations.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 14.
-/

@[expose] public section

universe u

open scoped Gradient Topology

section

variable {E1 : Type u} {E2 : Type u}
variable [NormedAddCommGroup E1] [NormedSpace ℝ E1]
variable [NormedAddCommGroup E2] [NormedSpace ℝ E2]

variable {f : E1 × E2 → ℝ} {g1 : E1 → EReal} {g2 : E2 → EReal}
variable {x1 : ℕ → E1} {x2 : ℕ → E2} {XStar : Set (E1 × E2)} {xStar : E1 × E2} {FOpt : ℝ}
variable {L1 L2 R : PosReal}

omit [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] in
/-- Every iterate objective gap is nonnegative because each iterate is
finite and `xStar` globally minimizes `F`. -/
lemma two_block_objective_gap_nonneg
    [hg1_proper : IsProperExtendedRealFunction g1]
    [hg2_proper : IsProperExtendedRealFunction g2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hxStar : IsMinOn (two_block_alternating_minimization_objective f.toEReal g1 g2) Set.univ xStar)
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal))
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (n : ℕ) :
    0 ≤ ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal - FOpt := by
  have hiter :=
    twoBlockIteratesMemEffectiveDomainAndInitialSublevel f g1 g2 x1 x2
      htraj hx0 n
  have hFx_bot : (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n) ≠ ⊥ := by
    -- The smooth term is real-valued, and the proper penalties never take the value `-∞`.
    rw [two_block_alternating_minimization_objective_apply, EReal.add_ne_bot_iff,
      EReal.add_ne_bot_iff]
    exact ⟨⟨by simp [Function.toEReal], hg1_proper.ne_bot (x1 n)⟩, hg2_proper.ne_bot (x2 n)⟩
  have hFx_coe :
      ((((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal : ℝ) : EReal) = (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n) := by
    exact EReal.coe_toReal (mem_effective_domain.mp hiter.1).ne hFx_bot
  have hlowerE : (FOpt : EReal) ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n) := by
    -- Compare the global minimizer `xStar` against the current iterate.
    have hmin := (isMinOn_iff.mp hxStar) (x1 n, x2 n) (by simp)
    simpa [hFOpt] using hmin
  have hlowerE' : (FOpt : EReal) ≤ ((((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal : ℝ) : EReal) := by
    rwa [← hFx_coe] at hlowerE
  have hlower : FOpt ≤ ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal := by
    exact_mod_cast hlowerE'
  linarith

omit [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] in
/-- A nonnegative two-block objective gap satisfying a quadratic recurrence is
bounded by the maximum of a geometric term and a sublinear term with the enlarged coefficient. -/
lemma two_block_objective_gap_le_of_quadratic_recurrence
    (γ : PosReal)
    (hγ :
      4 * (γ : ℝ) ≤ 8 * min (L1 : ℝ) (L2 : ℝ) * ((R : ℝ) ^ (2 : ℕ)))
    (ha_nonneg : ∀ n : ℕ, 0 ≤ ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal - FOpt)
    (hstep :
      ∀ n : ℕ,
        (((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal - FOpt) - (((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal - FOpt) ≥
          (1 / (γ : ℝ)) * ((((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal - FOpt) ^ (2 : ℕ)))
    (k : ℕ) (hk : 2 ≤ k) :
    ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 k, x2 k)).toReal - FOpt ≤
      max
        (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) *
          (((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0)).toReal - FOpt))
        ((8 * min (L1 : ℝ) (L2 : ℝ) * ((R : ℝ) ^ (2 : ℕ))) / ((k - 1 : ℕ) : ℝ)) := by
  -- Apply the scalar recurrence bound to the two-block objective-gap sequence.
  have hmain :=
    _root_.QuadraticStepRecurrence.le_max_geometric_or_sublinear
      (γ := (γ : ℝ)) (hγ := PosReal.coe_pos γ)
      ha_nonneg
      hstep
      hk
  -- Then enlarge the sublinear branch using the coefficient comparison `hγ`.
  have hsub :
      4 * (γ : ℝ) / ((k - 1 : ℕ) : ℝ) ≤
        (8 * min (L1 : ℝ) (L2 : ℝ) * ((R : ℝ) ^ (2 : ℕ))) / ((k - 1 : ℕ) : ℝ) := by
    exact div_le_div_of_nonneg_right hγ (by positivity)
  exact hmain.trans (max_le_max le_rfl hsub)

omit [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] in
/-- Properness of the penalty terms rules out the value `-∞` for the
two-block objective at every point. -/
lemma two_block_objective_ne_bot
    [hg1_proper : IsProperExtendedRealFunction g1]
    [hg2_proper : IsProperExtendedRealFunction g2]
    (y : E1 × E2) :
    (two_block_alternating_minimization_objective f.toEReal g1 g2) y ≠ ⊥ := by
  rcases y with ⟨y1, y2⟩
  -- The smooth term is real-valued, and proper penalties never attain `-∞`.
  rw [two_block_alternating_minimization_objective_apply, EReal.add_ne_bot_iff,
    EReal.add_ne_bot_iff]
  exact ⟨⟨by simp [Function.toEReal], hg1_proper.ne_bot y1⟩, hg2_proper.ne_bot y2⟩

omit [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] in
/-- On the effective domain, the objective is exactly the coercion of its
real value. -/
lemma two_block_objective_eq_coe_toReal_of_mem_effective_domain
    [IsProperExtendedRealFunction g1]
    [IsProperExtendedRealFunction g2]
    {y : E1 × E2} (hy : y ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2)) :
    ((((two_block_alternating_minimization_objective f.toEReal g1 g2) y).toReal : ℝ) : EReal) = (two_block_alternating_minimization_objective f.toEReal g1 g2) y := by
  -- Combine effective-domain finiteness with the global non-`⊥` fact.
  exact
    EReal.coe_toReal
      (mem_effective_domain.mp hy).ne
      (two_block_objective_ne_bot y)

omit [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] in
/-- The optimal pair attains the finite value `FOpt`, so it lies in the
effective domain of `F`. -/
lemma two_block_optimal_point_mem_effective_domain
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal)) :
    xStar ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2) := by
  -- Rewrite the optimal value through the finite real coercion `FOpt`.
  refine mem_effective_domain.mpr ?_
  simp [hFOpt]

omit [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] in
/-- The exact second-block update makes the next objective gap no larger
than the half-step objective gap. -/
lemma two_block_next_iterate_objective_gap_le_half_step_gap
    [hg1_proper : IsProperExtendedRealFunction g1]
    [hg2_proper : IsProperExtendedRealFunction g2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (n : ℕ) :
    ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal - FOpt ≤
      ((two_block_alternating_minimization_objective f.toEReal g1 g2) (two_block_alternating_minimization_half_step x1 x2 n)).toReal - FOpt := by
  let xHalf := two_block_alternating_minimization_half_step x1 x2 n
  have hhalf :=
    twoBlockHalfStepMemEffectiveDomainAndInitialSublevel f g1 g2 x1 x2
      htraj hx0 n
  have hnext_le_half : (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1)) ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf := by
    -- Compare the exact `x₂`-update against the previous second block on the frozen half-step
    -- slice.
    have hmin := (isMinOn_iff.mp (htraj.step_x2 n)) (x2 n) (by simp)
    simpa [xHalf, two_block_alternating_minimization_half_step] using hmin
  have hnext_real_le_half_real :
      ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal ≤ ((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal := by
    -- Convert the EReal descent inequality to a real inequality using finiteness of the
    -- half-step objective and global non-`⊥` for the current iterate.
    exact
      EReal.toReal_le_toReal
        hnext_le_half
        (two_block_objective_ne_bot (x1 (n + 1), x2 (n + 1)))
        (mem_effective_domain.mp hhalf.1).ne
  linarith

/-- The first-block partial infimum equals the optimal value at
`xStar.1`. -/
lemma two_block_x1_partial_infimum_eq_optimal_value
    (hxStar : IsMinOn (two_block_alternating_minimization_objective f.toEReal g1 g2) Set.univ xStar)
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal)) :
    (twoBlockX1PartialInfimum f g1 g2) xStar.1 = (FOpt : EReal) := by
  simpa only [hFOpt] using twoBlockX1PartialInfimumEqOptimalObjective f g1 g2 xStar hxStar

/-- The second-block partial infimum equals the optimal value at
`xStar.2`. -/
lemma two_block_x2_partial_infimum_eq_optimal_value
    (hxStar : IsMinOn (two_block_alternating_minimization_objective f.toEReal g1 g2) Set.univ xStar)
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal)) :
    (twoBlockX2PartialInfimum f g1 g2) xStar.2 = (FOpt : EReal) := by
  simpa only [hFOpt] using twoBlockX2PartialInfimumEqOptimalObjective f g1 g2 xStar hxStar

/-- The full two-block objective
`F(y₁, y₂) = f(y₁, y₂) + g₁(y₁) + g₂(y₂)` is convex once the smooth term and both penalties are
convex. -/
lemma two_block_objective_is_convex_function
    [IsProperExtendedRealFunction g1]
    [IsProperExtendedRealFunction g2]
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hg1_convex : is_convex_function g1)
    (hg2_convex : is_convex_function g2) :
    is_convex_function (two_block_alternating_minimization_objective f.toEReal g1 g2) := by
  let H : E1 × E2 → EReal := fun p ↦ (((f p : ℝ) : EReal)) + g2 p.2
  have hH_convex : is_convex_function H := by
    -- First package the smooth term with the second penalty into the canonical split owner.
    simpa [H] using
      (joint_convex_split_objective_is_convex_function
        hf_convex
        (fun z2 ↦ (‹IsProperExtendedRealFunction g2›.ne_bot z2))
        hg2_convex :
        is_convex_function (fun p : E1 × E2 ↦ (((f p : ℝ) : EReal)) + g2 p.2))
  have hg1_pair_convex : is_convex_function (fun p : E1 × E2 ↦ g1 p.1) := by
    -- Then pull the first penalty back along the product projection.
    simpa using
      is_convex_function_precompose_linearMap_add
        hg1_convex
        (LinearMap.fst ℝ E1 E2)
        (0 : E1)
  have hH_ne_bot : ∀ p : E1 × E2, H p ≠ ⊥ := by
    intro p
    exact (EReal.add_ne_bot_iff).2 ⟨by simp, ‹IsProperExtendedRealFunction g2›.ne_bot p.2⟩
  have hg1_pair_ne_bot : ∀ p : E1 × E2, g1 p.1 ≠ ⊥ :=
    fun p ↦ ‹IsProperExtendedRealFunction g1›.ne_bot p.1
  have hsum_convex : is_convex_function (fun p : E1 × E2 ↦ H p + g1 p.1) := by
    exact
      is_convex_function_pointwise_add
        hH_convex hg1_pair_convex hH_ne_bot hg1_pair_ne_bot
  -- Reattach the first penalty to recover the full two-block objective.
  change
    is_convex_function
      (fun p : E1 × E2 ↦ (((f p : ℝ) : EReal)) + g1 p.1 + g2 p.2)
  simpa [H, add_assoc, add_left_comm, add_comm] using hsum_convex

/-- The first full partial infimum
`φ₁(y₁) = inf_z₂ (two_block_alternating_minimization_objective f.toEReal g1 g2)(y₁, z₂)` is convex. -/
lemma two_block_x1_partial_infimum_is_convex
    [IsProperExtendedRealFunction g1]
    [IsProperExtendedRealFunction g2]
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hg1_convex : is_convex_function g1)
    (hg2_convex : is_convex_function g2) :
    is_convex_function (twoBlockX1PartialInfimum f g1 g2) := by
  have hF_convex :=
    two_block_objective_is_convex_function
      hf_convex hg1_convex hg2_convex
  -- Apply partial-infimum convexity directly to the full two-block objective.
  simpa [twoBlockX1PartialInfimum] using partial_infimum_is_convex_function hF_convex

/-- The second full partial infimum
`φ₂(y₂) = inf_z₁ (two_block_alternating_minimization_objective f.toEReal g1 g2)(z₁, y₂)` is convex. -/
lemma two_block_x2_partial_infimum_is_convex
    [IsProperExtendedRealFunction g1]
    [IsProperExtendedRealFunction g2]
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hg1_convex : is_convex_function g1)
    (hg2_convex : is_convex_function g2) :
    is_convex_function (twoBlockX2PartialInfimum f g1 g2) := by
  let H : E2 × E1 → EReal := fun yz ↦ (two_block_alternating_minimization_objective f.toEReal g1 g2) (yz.2, yz.1)
  have hH_convex : is_convex_function H := by
    have hF_convex :=
      two_block_objective_is_convex_function
        hf_convex hg1_convex hg2_convex
    -- Transport convexity of `F` through the coordinate swap `(y₂, z₁) ↦ (z₁, y₂)`.
    simpa [H, LinearEquiv.prodComm_apply] using!
      is_convex_function_precompose_linearMap_add
        hF_convex
        (LinearEquiv.prodComm ℝ E2 E1).toLinearMap
        (0 : E1 × E2)
  -- Apply partial-infimum convexity on the swapped fibers defining `φ₂`.
  simpa [H, twoBlockX2PartialInfimum] using partial_infimum_is_convex_function hH_convex

/-- The first inactive marginal
`η₁(y₁) = inf_z₂ (f(y₁, z₂) + g₂(z₂))` is convex. -/
lemma two_block_x1_inactive_marginal_is_convex
    [IsProperExtendedRealFunction g2]
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hg2_convex : is_convex_function g2) :
    is_convex_function (twoBlockX1InactiveMarginal f g2) := by
  let H : E1 × E2 → EReal := fun p ↦ (((f p : ℝ) : EReal)) + g2 p.2
  have hH_convex : is_convex_function H := by
    -- Package the smooth term and inactive penalty before taking the partial infimum.
    simpa [H] using
      (joint_convex_split_objective_is_convex_function
        hf_convex
        (fun z2 ↦ (‹IsProperExtendedRealFunction g2›.ne_bot z2))
        hg2_convex :
        is_convex_function (fun p : E1 × E2 ↦ (((f p : ℝ) : EReal)) + g2 p.2))
  -- The inactive marginal is the partial infimum of that split objective.
  simpa [H, twoBlockX1InactiveMarginal] using partial_infimum_is_convex_function hH_convex

/-- The second inactive marginal
`η₂(y₂) = inf_z₁ (f(z₁, y₂) + g₁(z₁))` is convex. -/
lemma two_block_x2_inactive_marginal_is_convex
    [IsProperExtendedRealFunction g1]
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hg1_convex : is_convex_function g1) :
    is_convex_function (twoBlockX2InactiveMarginal f g1) := by
  let hswap : E2 × E1 → ℝ := fun p ↦ f (p.2, p.1)
  have hswap_convex : ConvexOn ℝ Set.univ hswap := by
    let phi : E2 × E1 →ᵃ[ℝ] E1 × E2 :=
      (LinearEquiv.prodComm ℝ E2 E1).toLinearMap.toAffineMap
    -- Swap the coordinates so the active penalty again sits on the inactive factor.
    simpa [hswap, Function.comp, phi] using! hf_convex.comp_affineMap phi
  let H : E2 × E1 → EReal := fun p ↦ (((hswap p : ℝ) : EReal)) + g1 p.2
  have hH_convex : is_convex_function H := by
    -- Apply the same split-objective packaging after swapping the two coordinates.
    simpa [H] using
      (joint_convex_split_objective_is_convex_function
        hswap_convex
        (fun z1 ↦ (‹IsProperExtendedRealFunction g1›.ne_bot z1))
        hg1_convex :
        is_convex_function (fun p : E2 × E1 ↦ (((hswap p : ℝ) : EReal)) + g1 p.2))
  -- The second inactive marginal is the corresponding swapped partial infimum.
  simpa [H, hswap, twoBlockX2InactiveMarginal] using
    partial_infimum_is_convex_function hH_convex

/-- If `xStar` globally minimizes the full objective, then the optimal
second block actually attains the inactive marginal `η₁(xStar.1)`. -/
lemma two_block_x1_inactive_marginal_eq_optimal_witness_value
    [hg1_proper : IsProperExtendedRealFunction g1]
    [hg2_proper : IsProperExtendedRealFunction g2]
    (hxStar : IsMinOn (two_block_alternating_minimization_objective f.toEReal g1 g2) Set.univ xStar)
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal)) :
    (twoBlockX1InactiveMarginal f g2) xStar.1 = (((f xStar : ℝ) : EReal)) + g2 xStar.2 := by
  have hxStar_mem : xStar ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2) :=
    two_block_optimal_point_mem_effective_domain
      hFOpt
  have hg1_star_val :
      (((g1 xStar.1).toReal : ℝ) : EReal) = g1 xStar.1 :=
    twoBlockFirstPenaltyEqCoeToRealOfMemEffectiveDomain f g1 g2
      hxStar_mem
  apply le_antisymm
  · -- The optimal second block gives one witness in the defining fiber of `η₁(xStar.1)`.
    simpa using
      twoBlockX1InactiveMarginalLeOptimalWitness f g2 xStar
  · -- Global minimality on the full objective lets us cancel the finite active penalty term.
    refine le_sInf ?_
    rintro _ ⟨z2, rfl⟩
    have hmin := (isMinOn_iff.mp hxStar) (xStar.1, z2) (by simp)
    have hcancel :
        ((((f xStar : ℝ) : EReal) + g2 xStar.2) +
            (((g1 xStar.1).toReal : ℝ) : EReal)) ≤
          ((((f (xStar.1, z2) : ℝ) : EReal) + g2 z2) +
            (((g1 xStar.1).toReal : ℝ) : EReal)) := by
      have hxStar_eta : xStar = (xStar.1, xStar.2) := by
        cases xStar
        rfl
      have hmin' := hmin
      rw [hxStar_eta, two_block_alternating_minimization_objective_apply,
        two_block_alternating_minimization_objective_apply] at hmin'
      calc
        ((((f xStar : ℝ) : EReal) + g2 xStar.2) +
              (((g1 xStar.1).toReal : ℝ) : EReal))
            = ((((f xStar : ℝ) : EReal) + g2 xStar.2) + g1 xStar.1) := by
                rw [hg1_star_val]
        _ ≤ ((((f (xStar.1, z2) : ℝ) : EReal) + g2 z2) + g1 xStar.1) := by
              simpa [Function.toEReal, add_assoc, add_left_comm, add_comm] using hmin'
        _ = ((((f (xStar.1, z2) : ℝ) : EReal) + g2 z2) +
              (((g1 xStar.1).toReal : ℝ) : EReal)) := by
                rw [hg1_star_val]
    exact
      (EReal.addLECancellable_coe ((g1 xStar.1).toReal)).add_le_add_iff_right.mp hcancel

/-- Reattaching the active penalty to the optimal witness for `η₁`
compares the marginal value against `F_opt`. -/
lemma two_block_x1_inactive_marginal_add_active_penalty_le_optimal_value
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal)) :
    (twoBlockX1InactiveMarginal f g2) xStar.1 + g1 xStar.1 ≤ (FOpt : EReal) := by
  simpa only [hFOpt] using twoBlockX1InactiveMarginalAddActivePenaltyLeObjectiveAtStar f g1 g2 xStar

/-- If `xStar` globally minimizes the full objective, then the optimal
first block actually attains the inactive marginal `η₂(xStar.2)`. -/
lemma two_block_x2_inactive_marginal_eq_optimal_witness_value
    [hg1_proper : IsProperExtendedRealFunction g1]
    [hg2_proper : IsProperExtendedRealFunction g2]
    (hxStar : IsMinOn (two_block_alternating_minimization_objective f.toEReal g1 g2) Set.univ xStar)
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal)) :
    (twoBlockX2InactiveMarginal f g1) xStar.2 = (((f xStar : ℝ) : EReal)) + g1 xStar.1 := by
  have hxStar_mem : xStar ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2) :=
    two_block_optimal_point_mem_effective_domain
      hFOpt
  have hg2_star_val :
      (((g2 xStar.2).toReal : ℝ) : EReal) = g2 xStar.2 :=
    twoBlockSecondPenaltyEqCoeToRealOfMemEffectiveDomain f g1 g2
      hxStar_mem
  apply le_antisymm
  · -- The optimal first block gives one witness in the defining fiber of `η₂(xStar.2)`.
    simpa using
      twoBlockX2InactiveMarginalLeOptimalWitness f g1 xStar
  · -- Global minimality on the full objective lets us cancel the finite inactive penalty term.
    refine le_sInf ?_
    rintro _ ⟨z1, rfl⟩
    have hmin := (isMinOn_iff.mp hxStar) (z1, xStar.2) (by simp)
    have hcancel :
        ((((f xStar : ℝ) : EReal) + g1 xStar.1) +
            (((g2 xStar.2).toReal : ℝ) : EReal)) ≤
          ((((f (z1, xStar.2) : ℝ) : EReal) + g1 z1) +
            (((g2 xStar.2).toReal : ℝ) : EReal)) := by
      have hxStar_eta : xStar = (xStar.1, xStar.2) := by
        cases xStar
        rfl
      have hmin' := hmin
      rw [hxStar_eta, two_block_alternating_minimization_objective_apply,
        two_block_alternating_minimization_objective_apply] at hmin'
      calc
        ((((f xStar : ℝ) : EReal) + g1 xStar.1) +
              (((g2 xStar.2).toReal : ℝ) : EReal))
            = ((((f xStar : ℝ) : EReal) + g1 xStar.1) + g2 xStar.2) := by
                rw [hg2_star_val]
        _ ≤ ((((f (z1, xStar.2) : ℝ) : EReal) + g1 z1) + g2 xStar.2) := by
              simpa [Function.toEReal, add_assoc] using hmin'
        _ = ((((f (z1, xStar.2) : ℝ) : EReal) + g1 z1) +
              (((g2 xStar.2).toReal : ℝ) : EReal)) := by
                rw [hg2_star_val]
    exact
      (EReal.addLECancellable_coe ((g2 xStar.2).toReal)).add_le_add_iff_right.mp hcancel

/-- Reattaching the inactive penalty to the optimal witness for `η₂`
compares that marginal value against `F_opt`. -/
lemma two_block_x2_inactive_marginal_add_inactive_penalty_le_optimal_value
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal)) :
    (twoBlockX2InactiveMarginal f g1) xStar.2 + g2 xStar.2 ≤ (FOpt : EReal) := by
  simpa only [hFOpt] using twoBlockX2InactiveMarginalAddInactivePenaltyLeObjectiveAtStar f g1 g2 xStar

/-- For the split objective `H(y, v) = h(y, v) + q(v)`, a uniform supporting bound
on a fixed competitor fiber descends to its infimum when the base fiber attains its infimum. -/
lemma partial_infimum_support_of_exact_fiber_minimizer
    {E : Type u} {V : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : E × V → ℝ} {q : V → EReal} {x0 : E} {v0 : V} {y : E} {g : Module.Dual ℝ E}
    (hattained :
      sInf (Set.range (fun v : V ↦ (((h (x0, v) : ℝ) : EReal)) + q v)) =
        (((h (x0, v0) : ℝ) : EReal)) + q v0)
    (hsupport :
      ∀ v : V,
        (((h (y, v) : ℝ) : EReal)) + q v ≥
          ((((h (x0, v0) : ℝ) : EReal)) + q v0) + (g (y - x0) : EReal)) :
    sInf (Set.range (fun v : V ↦ (((h (y, v) : ℝ) : EReal)) + q v)) ≥
      sInf (Set.range (fun v : V ↦ (((h (x0, v) : ℝ) : EReal)) + q v)) +
        (g (y - x0) : EReal) := by
  -- Descend the supplied fixed-competitor pair support to the fiber infimum by rewriting the base
  -- fiber through its attained minimizer.
  simpa using
    partialInfimumSupportAtFixedPointOfAttainedPairSupport
      (fun yz : E × V ↦ (((h yz : ℝ) : EReal)) + q yz.2)
      x0 v0 y g
      hattained
      hsupport

/-- Once a uniform mixed pair-support inequality is available for the
inactive `x₂` fibers, it descends directly to the first-block marginal `η₁`. -/
lemma two_block_x1_inactive_marginal_support_of_pair_support
    (n : ℕ)
    (hattained :
      sInf (Set.range (fun z2 : E2 ↦ (((f (x1 n, z2) : ℝ) : EReal)) + g2 z2)) =
        (((f (x1 n, x2 n) : ℝ) : EReal)) + g2 (x2 n))
    (hpair_support :
      ∀ y1 : E1, ∀ z2 : E2,
        (((f (y1, z2) : ℝ) : EReal)) + g2 z2 ≥
          ((((f (x1 n, x2 n) : ℝ) : EReal)) + g2 (x2 n)) +
            (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (y1 - x1 n) : EReal)) :
    ∀ y1 : E1,
      sInf (Set.range (fun z2 : E2 ↦ (((f (y1, z2) : ℝ) : EReal)) + g2 z2)) ≥
        sInf (Set.range (fun z2 : E2 ↦ (((f (x1 n, z2) : ℝ) : EReal)) + g2 z2)) +
          (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (y1 - x1 n) : EReal) := by
  intro y1
  -- Descend the pair-support inequality to the partial infimum by rewriting the attained base
  -- fiber through the current second-block minimizer.
  simpa using
    partial_infimum_support_of_attained_pair_support
      (fun yz : E1 × E2 ↦ (((f yz : ℝ) : EReal)) + g2 yz.2)
      (x1 n) (x2 n)
      (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n))
      hattained
      (by
        intro y1 z2
        simpa using hpair_support y1 z2)
      y1

/-- The symmetric mixed pair-support inequality descends to the
second-block marginal `η₂`. -/
lemma two_block_x2_inactive_marginal_support_of_pair_support
    (n : ℕ)
    (hattained :
      sInf (Set.range (fun z1 : E1 ↦ (((f (z1, x2 n) : ℝ) : EReal)) + g1 z1)) =
        (((f (x1 (n + 1), x2 n) : ℝ) : EReal)) + g1 (x1 (n + 1)))
    (hpair_support :
      ∀ y2 : E2, ∀ z1 : E1,
        (((f (z1, y2) : ℝ) : EReal)) + g1 z1 ≥
          ((((f (x1 (n + 1), x2 n) : ℝ) : EReal)) + g1 (x1 (n + 1))) +
            (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (y2 - x2 n) : EReal)) :
    ∀ y2 : E2,
      sInf (Set.range (fun z1 : E1 ↦ (((f (z1, y2) : ℝ) : EReal)) + g1 z1)) ≥
        sInf (Set.range (fun z1 : E1 ↦ (((f (z1, x2 n) : ℝ) : EReal)) + g1 z1)) +
          (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (y2 - x2 n) : EReal) := by
  intro y2
  -- Descend the symmetric pair-support inequality to the partial infimum by rewriting the
  -- attained base fiber through the half-step first-block minimizer.
  simpa using
    partial_infimum_support_of_attained_pair_support
      (fun yz : E2 × E1 ↦ (((f (yz.2, yz.1) : ℝ) : EReal)) + g1 yz.2)
      (x2 n) (x1 (n + 1))
      (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n))
      hattained
      (by
        intro y2 z1
        simpa [add_comm] using hpair_support y2 z1)
      y2

/-- Convexity of the smooth term gives the first-order support inequality
on the frozen current second-block slice `y₁ ↦ f(y₁, x₂^n)`. -/
lemma two_block_x1_frozen_slice_support_at_current_second_block
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_x1_smooth :
      ∀ z2 : E2, is_l_smooth_on (fun y1 ↦ f (y1, z2)) Set.univ (PosReal.toNNReal L1))
    (n : ℕ) (y1 : E1) :
    f (y1, x2 n) ≥
      f (x1 n, x2 n) +
        fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (y1 - x1 n) := by
  have hslice_convex : ConvexOn ℝ Set.univ (fun z1 ↦ f (z1, x2 n)) := by
    let phi : E1 →ᵃ[ℝ] E1 × E2 :=
      (LinearMap.inl ℝ E1 E2).toAffineMap + AffineMap.const ℝ E1 (0, x2 n)
    have hphi : (fun z1 ↦ phi z1) = fun z1 ↦ (z1, x2 n) := by
      funext z1
      simp [phi]
    -- Restrict joint convexity to the frozen second-block affine slice.
    simpa [Function.comp, hphi] using! hf_convex.comp_affineMap phi
  have hdiff : DifferentiableAt ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) := by
    -- Global `L₁`-smoothness makes the frozen slice differentiable at the current iterate.
    exact
      (is_l_smooth_on_iff.mp (hf_x1_smooth (x2 n))).1 (x1 n) (by simp)
  -- Apply the generic real-valued first-order support inequality to the frozen slice.
  simpa using convexRealSupportUnivFDeriv hslice_convex hdiff

/-- Exact minimization of the current second-block slice implies the
inactive-slice support inequality at the current first block. -/
lemma two_block_x1_inactive_slice_support_at_current_first_block
    [hg1_proper : IsProperExtendedRealFunction g1]
    [hg2_proper : IsProperExtendedRealFunction g2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (n : ℕ) :
    ∀ z2 : E2,
      (((f (x1 n, z2) : ℝ) : EReal) + g2 z2) ≥
        (((f (x1 n, x2 n) : ℝ) : EReal) + g2 (x2 n)) := by
  have hiter :=
    twoBlockIteratesMemEffectiveDomainAndInitialSublevel f g1 g2 x1 x2
      htraj hx0 n
  have hg1_coe :
      (((g1 (x1 n)).toReal : ℝ) : EReal) = g1 (x1 n) :=
    twoBlockFirstPenaltyEqCoeToRealOfMemEffectiveDomain f g1 g2
      hiter.1
  have hmin :
      IsMinOn
        (two_block_alternating_minimization_x2_objective f.toEReal g1 g2 (x1 n))
        Set.univ
        (x2 n) :=
    twoBlockCurrentX2ObjectiveIsMinOn f g1 g2 x1 x2
      htraj n
  intro z2
  have hslice : (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n) ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, z2) := by
    -- The current second block minimizes the frozen `x₁^n` objective.
    simpa using (isMinOn_iff.mp hmin) z2 (by simp)
  have hcancel :
      ((((f (x1 n, x2 n) : ℝ) : EReal) + g2 (x2 n)) +
          (((g1 (x1 n)).toReal : ℝ) : EReal)) ≤
        ((((f (x1 n, z2) : ℝ) : EReal) + g2 z2) +
          (((g1 (x1 n)).toReal : ℝ) : EReal)) := by
    -- Rewrite both full objective values so that the common finite active penalty can be canceled.
    simpa [two_block_alternating_minimization_objective_apply, hg1_coe,
      add_assoc, add_left_comm, add_comm] using hslice
  exact
    (EReal.addLECancellable_coe ((g1 (x1 n)).toReal)).add_le_add_iff_right.mp hcancel

/-- Convexity of the smooth term gives the first-order support inequality
on the frozen half-step first-block slice `y₂ ↦ f(x₁^{n+1}, y₂)`. -/
lemma two_block_x2_frozen_slice_support_at_half_step_first_block
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_x2_smooth :
      ∀ z1 : E1, is_l_smooth_on (fun y2 ↦ f (z1, y2)) Set.univ (PosReal.toNNReal L2))
    (n : ℕ) (y2 : E2) :
    f (x1 (n + 1), y2) ≥
      f (x1 (n + 1), x2 n) +
        fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (y2 - x2 n) := by
  have hslice_convex : ConvexOn ℝ Set.univ (fun z2 ↦ f (x1 (n + 1), z2)) := by
    let phi : E2 →ᵃ[ℝ] E1 × E2 :=
      (LinearMap.inr ℝ E1 E2).toAffineMap + AffineMap.const ℝ E2 (x1 (n + 1), 0)
    have hphi : (fun z2 ↦ phi z2) = fun z2 ↦ (x1 (n + 1), z2) := by
      funext z2
      simp [phi]
    -- Restrict joint convexity to the frozen first-block affine slice.
    simpa [Function.comp, hphi] using! hf_convex.comp_affineMap phi
  have hdiff : DifferentiableAt ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) := by
    -- Global `L₂`-smoothness makes the frozen slice differentiable at the current iterate.
    exact
      (is_l_smooth_on_iff.mp (hf_x2_smooth (x1 (n + 1)))).1 (x2 n) (by simp)
  -- Apply the generic real-valued first-order support inequality to the frozen slice.
  simpa using convexRealSupportUnivFDeriv hslice_convex hdiff

/-- Exact minimization of the half-step first-block slice implies the
inactive-slice support inequality at the current second block. -/
lemma two_block_x2_inactive_slice_support_at_current_second_block
    [hg1_proper : IsProperExtendedRealFunction g1]
    [hg2_proper : IsProperExtendedRealFunction g2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (n : ℕ) :
    ∀ z1 : E1,
      (((f (z1, x2 n) : ℝ) : EReal) + g1 z1) ≥
        (((f (x1 (n + 1), x2 n) : ℝ) : EReal) + g1 (x1 (n + 1))) := by
  have hhalf :=
    twoBlockHalfStepMemEffectiveDomainAndInitialSublevel f g1 g2 x1 x2
      htraj hx0 n
  have hg2_coe :
      (((g2 (x2 n)).toReal : ℝ) : EReal) = g2 (x2 n) := by
    simpa [two_block_alternating_minimization_half_step] using
      twoBlockSecondPenaltyEqCoeToRealOfMemEffectiveDomain f g1 g2
        hhalf.1
  have hmin :
      IsMinOn
        (two_block_alternating_minimization_x1_objective f.toEReal g1 g2 (x2 n))
        Set.univ
        (x1 (n + 1)) := by
    simpa [Nat.succ_eq_add_one] using htraj.step_x1 n
  intro z1
  have hslice : (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 n) ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (z1, x2 n) := by
    -- The half-step first block minimizes the frozen `x₂^n` objective.
    simpa [Nat.succ_eq_add_one, two_block_alternating_minimization_half_step] using
      (isMinOn_iff.mp hmin) z1 (by simp)
  have hcancel :
      ((((f (x1 (n + 1), x2 n) : ℝ) : EReal) + g1 (x1 (n + 1))) +
          (((g2 (x2 n)).toReal : ℝ) : EReal)) ≤
        ((((f (z1, x2 n) : ℝ) : EReal) + g1 z1) +
          (((g2 (x2 n)).toReal : ℝ) : EReal)) := by
    -- Rewrite both full objective values so that the common finite inactive penalty can be
    -- canceled.
    simpa [two_block_alternating_minimization_objective_apply, hg2_coe,
      add_assoc, add_left_comm, add_comm] using hslice
  exact
    (EReal.addLECancellable_coe ((g2 (x2 n)).toReal)).add_le_add_iff_right.mp hcancel

/-- Once the full support inequality is known against the
fixed competitor `xStar`, it descends to the first inactive marginal `η₁`. -/
lemma two_block_x1_inactive_marginal_support_at_xStar_of_pair_support
    [IsProperExtendedRealFunction g1]
    [IsProperExtendedRealFunction g2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (n : ℕ)
    (hpair_support :
      ∀ z2 : E2,
        (((f (xStar.1, z2) : ℝ) : EReal)) + g2 z2 ≥
          ((((f (x1 n, x2 n) : ℝ) : EReal)) + g2 (x2 n)) +
            (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) : EReal)) :
    (twoBlockX1InactiveMarginal f g2) xStar.1 ≥
      (twoBlockX1InactiveMarginal f g2) (x1 n) +
        (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) : EReal) := by
  have hattained :
      sInf (Set.range (fun z2 : E2 ↦ (((f (x1 n, z2) : ℝ) : EReal)) + g2 z2)) =
        (((f (x1 n, x2 n) : ℝ) : EReal)) + g2 (x2 n) := by
    -- Rewrite the current marginal through the exact current second-block minimizer.
    simpa using
      twoBlockX1InactiveMarginalEqCurrentValue f g1 g2 x1 x2 n htraj hx0
  -- Descend the fixed-competitor pair support to the marginal by rewriting the attained base
  -- fiber through `x₂ⁿ`.
  simpa [twoBlockX1InactiveMarginal] using
    partialInfimumSupportAtFixedPointOfAttainedPairSupport
      (fun yz : E1 × E2 ↦ (((f yz : ℝ) : EReal)) + g2 yz.2)
      (x1 n) (x2 n) xStar.1
      (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n))
      hattained
      hpair_support

/-- Once the full support inequality is known against the
fixed competitor `xStar`, it descends to the second inactive marginal `η₂`. -/
lemma two_block_x2_inactive_marginal_support_at_xStar_of_pair_support
    [IsProperExtendedRealFunction g1]
    [IsProperExtendedRealFunction g2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (n : ℕ)
    (hpair_support :
      ∀ z1 : E1,
        (((f (z1, xStar.2) : ℝ) : EReal)) + g1 z1 ≥
          ((((f (x1 (n + 1), x2 n) : ℝ) : EReal)) + g1 (x1 (n + 1))) +
            (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) : EReal)) :
    (twoBlockX2InactiveMarginal f g1) xStar.2 ≥
      (twoBlockX2InactiveMarginal f g1) (x2 n) +
        (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) : EReal) := by
  have hattained :
      sInf (Set.range (fun z1 : E1 ↦ (((f (z1, x2 n) : ℝ) : EReal)) + g1 z1)) =
        (((f (x1 (n + 1), x2 n) : ℝ) : EReal)) + g1 (x1 (n + 1)) := by
    -- Rewrite the current marginal through the exact half-step first-block minimizer.
    simpa using
      twoBlockX2InactiveMarginalEqCurrentValue f g1 g2 x1 x2 n htraj hx0
  -- Descend the fixed-competitor pair support to the marginal by rewriting the attained half-step
  -- fiber through `x₁^{n+1}`.
  simpa [twoBlockX2InactiveMarginal] using
    partialInfimumSupportAtFixedPointOfAttainedPairSupport
      (fun yz : E2 × E1 ↦ (((f (yz.2, yz.1) : ℝ) : EReal)) + g1 yz.2)
      (x2 n) (x1 (n + 1)) xStar.2
      (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n))
      hattained
      hpair_support

/-- Adding back the frozen inactive penalty turns the current first-block
slice support inequality into support for the split objective on the active slice
`y₁ ↦ f(y₁, x₂^n) + g₂(x₂^n)`. -/
lemma two_block_x1_split_objective_support_on_active_slice
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_x1_smooth :
      ∀ z2 : E2, is_l_smooth_on (fun y1 ↦ f (y1, z2)) Set.univ (PosReal.toNNReal L1))
    (n : ℕ) (y1 : E1) :
    (((f (y1, x2 n) : ℝ) : EReal)) + g2 (x2 n) ≥
      ((((f (x1 n, x2 n) : ℝ) : EReal)) + g2 (x2 n)) +
        (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (y1 - x1 n) : EReal) := by
  have hslice_support :
      f (y1, x2 n) ≥
        f (x1 n, x2 n) +
          fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (y1 - x1 n) := by
    -- Reuse the real-valued frozen-slice first-order support inequality before reattaching the
    -- constant inactive penalty term.
    simpa using
      two_block_x1_frozen_slice_support_at_current_second_block
        hf_convex hf_x1_smooth n y1
  have hslice_support_le :
      f (x1 n, x2 n) +
          fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (y1 - x1 n) ≤
        f (y1, x2 n) := by
    linarith
  have hslice_support_ereal :
      ((((f (x1 n, x2 n) : ℝ) : EReal)) +
          (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (y1 - x1 n) : EReal)) ≤
        (((f (y1, x2 n) : ℝ) : EReal)) := by
    exact_mod_cast hslice_support_le
  -- Add the same inactive penalty to both sides and normalize the affine term.
  simpa [add_assoc, add_left_comm, add_comm] using
    add_le_add_right hslice_support_ereal (g2 (x2 n))

/-- Adding back the frozen active penalty turns the current second-block
slice support inequality into support for the split objective on the active slice
`y₂ ↦ f(x₁^{n+1}, y₂) + g₁(x₁^{n+1})`. -/
lemma two_block_x2_split_objective_support_on_active_slice
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_x2_smooth :
      ∀ z1 : E1, is_l_smooth_on (fun y2 ↦ f (z1, y2)) Set.univ (PosReal.toNNReal L2))
    (n : ℕ) (y2 : E2) :
    (((f (x1 (n + 1), y2) : ℝ) : EReal)) + g1 (x1 (n + 1)) ≥
      ((((f (x1 (n + 1), x2 n) : ℝ) : EReal)) + g1 (x1 (n + 1))) +
        (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (y2 - x2 n) : EReal) := by
  have hslice_support :
      f (x1 (n + 1), y2) ≥
        f (x1 (n + 1), x2 n) +
          fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (y2 - x2 n) := by
    -- Reuse the real-valued half-step slice support inequality before reattaching the constant
    -- active penalty term.
    simpa using
      two_block_x2_frozen_slice_support_at_half_step_first_block
        hf_convex hf_x2_smooth n y2
  have hslice_support_le :
      f (x1 (n + 1), x2 n) +
          fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (y2 - x2 n) ≤
        f (x1 (n + 1), y2) := by
    linarith
  have hslice_support_ereal :
      ((((f (x1 (n + 1), x2 n) : ℝ) : EReal)) +
          (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (y2 - x2 n) : EReal)) ≤
        (((f (x1 (n + 1), y2) : ℝ) : EReal)) := by
    exact_mod_cast hslice_support_le
  -- Add the same active penalty to both sides and normalize the affine term.
  simpa [add_assoc, add_left_comm, add_comm] using
    add_le_add_right hslice_support_ereal (g1 (x1 (n + 1)))

private lemma two_block_x1_inactive_marginal_eq_current_value_of_problem
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (n : ℕ) :
    sInf (Set.range (fun z2 : E2 ↦ (((f (x1 n, z2) : ℝ) : EReal)) + g2 z2)) =
      (((f (x1 n, x2 n) : ℝ) : EReal)) + g2 (x2 n) := by
  simpa using @twoBlockX1InactiveMarginalEqCurrentValue _ _ _ _ f g1 g2 x1 x2 n
        hproblem.g1_proper hproblem.g2_proper htraj hx0

private lemma two_block_x2_inactive_marginal_eq_current_value_of_problem
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (n : ℕ) :
    sInf (Set.range (fun z1 : E1 ↦ (((f (z1, x2 n) : ℝ) : EReal)) + g1 z1)) =
      (((f (x1 (n + 1), x2 n) : ℝ) : EReal)) + g1 (x1 (n + 1)) := by
  simpa using @twoBlockX2InactiveMarginalEqCurrentValue _ _ _ _ f g1 g2 x1 x2 n
        hproblem.g1_proper hproblem.g2_proper htraj hx0

private lemma two_block_objective_gap_nonneg_of_problem
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hxStar : IsMinOn (two_block_alternating_minimization_objective f.toEReal g1 g2) Set.univ xStar)
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal))
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (n : ℕ) :
    0 ≤ ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal - FOpt := by
  exact two_block_objective_gap_nonneg (hg1_proper := hproblem.g1_proper)
    (hg2_proper := hproblem.g2_proper) htraj hxStar hFOpt hx0 n

/-- At an attained current second-block minimizer, the first frozen-slice derivative
supports the first inactive marginal at a competitor with marginal value above bottom. -/
private lemma two_block_x1_partial_infimum_support_at_current_iterate
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (hxStar_eta1_ne_bot : (twoBlockX1InactiveMarginal f g2) xStar.1 ≠ ⊥)
    (n : ℕ) :
    (twoBlockX1InactiveMarginal f g2) xStar.1 ≥
      (twoBlockX1InactiveMarginal f g2) (x1 n) +
        (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) : EReal) := by
  have hiter :=
    twoBlockIteratesMemEffectiveDomainAndInitialSublevel f g1 g2 x1 x2
      htraj hx0 n
  have hslice_diff :
      DifferentiableAt ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) := by
    -- The frozen first-block slice is differentiable at the current iterate by the `L₁` smoothness bound.
    exact
      (is_l_smooth_on_iff.mp (hproblem.f_x1_smooth (x2 n))).1
        (x1 n) (by simp)
  have hv0_mem :
      x2 n ∈ effective_domain (fun z2 : E2 ↦ (((f (x1 n, z2) : ℝ) : EReal)) + g2 z2) := by
    -- The current pair is finite, so the attained inactive witness value at `x₂ⁿ` is finite too.
    refine mem_effective_domain.mpr <| lt_top_iff_ne_top.mpr ?_
    intro htop
    have hF_top : (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n) = ⊤ := by
      calc
        (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)
            = ((((f (x1 n, x2 n) : ℝ) : EReal)) + g2 (x2 n)) + g1 (x1 n) := by
                simp [two_block_alternating_minimization_objective_apply, add_assoc, add_left_comm,
                  add_comm]
        _ = ⊤ + g1 (x1 n) := by rw [htop]
        _ = ⊤ := by
              rw [EReal.top_add_of_ne_bot (hproblem.g1_proper.ne_bot (x1 n))]
    exact (mem_effective_domain.mp hiter.1).ne hF_top
  -- Specialize the generic touched-majorant bridge to the attained inactive marginal at
  -- `(x₁ⁿ, x₂ⁿ)` and the fixed competitor `xStar.1`.
  simpa [twoBlockX1InactiveMarginal] using
    attained_inactive_marginal_support_of_joint_convex_split_objective
      (h := f)
      (q := g2)
      (x0 := x1 n)
      (y := xStar.1)
      (v0 := x2 n)
      hproblem.f_convex
      (fun z2 ↦ hproblem.g2_proper.ne_bot z2)
      hproblem.g2_convex
      hslice_diff
      hv0_mem
      (two_block_x1_inactive_marginal_eq_current_value_of_problem htraj hx0 n)
      (two_block_x1_inactive_slice_support_at_current_first_block
      (hg1_proper := hproblem.g1_proper) (hg2_proper := hproblem.g2_proper) htraj hx0 n)
      (by simpa [twoBlockX1InactiveMarginal] using hxStar_eta1_ne_bot)

/-- At the half-step first-block minimizer, the second frozen-slice derivative
supports the second inactive marginal at a competitor with marginal value above bottom. -/
private lemma two_block_x2_partial_infimum_support_at_half_step
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (hxStar_eta2_ne_bot : (twoBlockX2InactiveMarginal f g1) xStar.2 ≠ ⊥)
    (n : ℕ) :
    (twoBlockX2InactiveMarginal f g1) xStar.2 ≥
      (twoBlockX2InactiveMarginal f g1) (x2 n) +
        (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) : EReal) := by
  have hhalf :=
    twoBlockHalfStepMemEffectiveDomainAndInitialSublevel f g1 g2 x1 x2
      htraj hx0 n
  have hslice_diff :
      DifferentiableAt ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) := by
    -- The frozen second-block slice is differentiable at the half-step base point by `L₂`-smoothness.
    exact
      (is_l_smooth_on_iff.mp (hproblem.f_x2_smooth (x1 (n + 1)))).1
        (x2 n) (by simp)
  have hv0_mem :
      x1 (n + 1) ∈
        effective_domain (fun z1 : E1 ↦ (((f (z1, x2 n) : ℝ) : EReal)) + g1 z1) := by
    -- The half-step pair is finite, so the attained inactive witness value at `x₁ⁿ⁺¹` is finite.
    refine mem_effective_domain.mpr <| lt_top_iff_ne_top.mpr ?_
    intro htop
    have hF_top : (two_block_alternating_minimization_objective f.toEReal g1 g2) (two_block_alternating_minimization_half_step x1 x2 n) = ⊤ := by
      calc
        (two_block_alternating_minimization_objective f.toEReal g1 g2) (two_block_alternating_minimization_half_step x1 x2 n)
            = ((((f (x1 (n + 1), x2 n) : ℝ) : EReal)) + g1 (x1 (n + 1))) + g2 (x2 n) := by
                simp [two_block_alternating_minimization_objective_apply,
                  two_block_alternating_minimization_half_step, add_assoc, add_left_comm, add_comm]
        _ = ⊤ + g2 (x2 n) := by rw [htop]
        _ = ⊤ := by
              rw [EReal.top_add_of_ne_bot (hproblem.g2_proper.ne_bot (x2 n))]
    exact (mem_effective_domain.mp hhalf.1).ne hF_top
  -- Specialize the generic touched-majorant bridge to the attained inactive marginal at the
  -- half-step pair `(x₁ⁿ⁺¹, x₂ⁿ)` and the fixed competitor `xStar.2`.
  simpa [twoBlockX2InactiveMarginal] using
    attained_inactive_marginal_support_of_joint_convex_split_objective
      (h := fun p : E2 × E1 ↦ f (p.2, p.1))
      (q := g1)
      (x0 := x2 n)
      (y := xStar.2)
      (v0 := x1 (n + 1))
      (by
        let phi : E2 × E1 →ᵃ[ℝ] E1 × E2 :=
          (LinearEquiv.prodComm ℝ E2 E1).toLinearMap.toAffineMap
        -- Swap the product coordinates so the generic split-objective bridge sees the active
        -- variable in first position.
        simpa [Function.comp, phi] using! hproblem.f_convex.comp_affineMap phi)
      (fun z1 ↦ hproblem.g1_proper.ne_bot z1)
      hproblem.g1_convex
      hslice_diff
      hv0_mem
      (two_block_x2_inactive_marginal_eq_current_value_of_problem htraj hx0 n)
      (two_block_x2_inactive_slice_support_at_current_second_block
      (hg1_proper := hproblem.g1_proper) (hg2_proper := hproblem.g2_proper) htraj hx0 n)
      (by simpa [twoBlockX2InactiveMarginal] using hxStar_eta2_ne_bot)

/-- Once the direct marginal support at `xStar.1` is known, any point on
the fixed `xStar.1` fiber inherits the same lower bound because the marginal is an infimum. -/
private lemma two_block_x1_support_on_xStar_fiber_of_partial_infimum_support
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (hxStar_eta1_ne_bot : (twoBlockX1InactiveMarginal f g2) xStar.1 ≠ ⊥)
    (n : ℕ) :
    ∀ z2 : E2,
      (((f (xStar.1, z2) : ℝ) : EReal)) + g2 z2 ≥
        ((((f (x1 n, x2 n) : ℝ) : EReal)) + g2 (x2 n)) +
          (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) : EReal) := by
  intro z2
  have hmarg :
      (twoBlockX1InactiveMarginal f g2) xStar.1 ≥
        (twoBlockX1InactiveMarginal f g2) (x1 n) +
          (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) : EReal) := by
    -- Invoke the direct marginal-support bridge once it is available.
    simpa using
      two_block_x1_partial_infimum_support_at_current_iterate
        htraj hx0 hxStar_eta1_ne_bot n
  have hcurrent_value :
      (twoBlockX1InactiveMarginal f g2) (x1 n) = (((f (x1 n, x2 n) : ℝ) : EReal)) + g2 (x2 n) := by
    -- Rewrite the current marginal through its attained current-fiber minimizer.
    simpa using
      two_block_x1_inactive_marginal_eq_current_value_of_problem htraj hx0 n
  have hfiber :
      (twoBlockX1InactiveMarginal f g2) xStar.1 ≤ (((f (xStar.1, z2) : ℝ) : EReal)) + g2 z2 := by
    -- Every point on the fixed `xStar.1` fiber dominates the infimum defining `η₁(xStar.1)`.
    exact sInf_le ⟨z2, by simp⟩
  calc
    ((((f (x1 n, x2 n) : ℝ) : EReal)) + g2 (x2 n)) +
        (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) : EReal)
        = (twoBlockX1InactiveMarginal f g2) (x1 n) +
            (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) : EReal) := by
              rw [hcurrent_value]
    _ ≤ (twoBlockX1InactiveMarginal f g2) xStar.1 := hmarg
    _ ≤ (((f (xStar.1, z2) : ℝ) : EReal)) + g2 z2 := hfiber

/-- Once the direct marginal support at `xStar.2` is known, any point on
the fixed `xStar.2` fiber inherits the same lower bound because the marginal is an infimum. -/
private lemma two_block_x2_support_on_xStar_fiber_of_partial_infimum_support
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (hxStar_eta2_ne_bot : (twoBlockX2InactiveMarginal f g1) xStar.2 ≠ ⊥)
    (n : ℕ) :
    ∀ z1 : E1,
      (((f (z1, xStar.2) : ℝ) : EReal)) + g1 z1 ≥
        ((((f (x1 (n + 1), x2 n) : ℝ) : EReal)) + g1 (x1 (n + 1))) +
          (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) : EReal) := by
  intro z1
  have hmarg :
      (twoBlockX2InactiveMarginal f g1) xStar.2 ≥
        (twoBlockX2InactiveMarginal f g1) (x2 n) +
          (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) : EReal) := by
    -- Invoke the symmetric direct marginal-support bridge once it is available.
    simpa using
      two_block_x2_partial_infimum_support_at_half_step
        htraj hx0 hxStar_eta2_ne_bot n
  have hcurrent_value :
      (twoBlockX2InactiveMarginal f g1) (x2 n) = (((f (x1 (n + 1), x2 n) : ℝ) : EReal)) + g1 (x1 (n + 1)) := by
    -- Rewrite the half-step marginal through its attained first-block minimizer.
    simpa using
      two_block_x2_inactive_marginal_eq_current_value_of_problem htraj hx0 n
  have hfiber :
      (twoBlockX2InactiveMarginal f g1) xStar.2 ≤ (((f (z1, xStar.2) : ℝ) : EReal)) + g1 z1 := by
    -- Every point on the fixed `xStar.2` fiber dominates the infimum defining `η₂(xStar.2)`.
    exact sInf_le ⟨z1, by simp⟩
  calc
    ((((f (x1 (n + 1), x2 n) : ℝ) : EReal)) + g1 (x1 (n + 1))) +
        (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) : EReal)
        = (twoBlockX2InactiveMarginal f g1) (x2 n) +
            (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) : EReal) := by
              rw [hcurrent_value]
    _ ≤ (twoBlockX2InactiveMarginal f g1) xStar.2 := hmarg
    _ ≤ (((f (z1, xStar.2) : ℝ) : EReal)) + g1 z1 := hfiber

/-- Moving only the first block along the segment from `x₁^n` to
`xStar.1` can only shrink the distance to the optimizer pair. -/
lemma two_block_x1_trial_point_distance_le_current_distance
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖((((1 - t) • x1 n + t • xStar.1), x2 n) : E1 × E2) - xStar‖ ≤ ‖(x1 n, x2 n) - xStar‖ := by
  rcases ht with ⟨ht_nonneg, ht_le_one⟩
  have hcoeff_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht_le_one
  have hfst :
      ‖((1 - t) • x1 n + t • xStar.1) - xStar.1‖ ≤ ‖x1 n - xStar.1‖ := by
    have hdisp :
        ((1 - t) • x1 n + t • xStar.1) - xStar.1 =
          (1 - t) • (x1 n - xStar.1) := by
      module
    calc
      ‖((1 - t) • x1 n + t • xStar.1) - xStar.1‖
          = ‖(1 - t) • (x1 n - xStar.1)‖ := by rw [hdisp]
      _ = |1 - t| * ‖x1 n - xStar.1‖ := norm_smul _ _
      _ = (1 - t) * ‖x1 n - xStar.1‖ := by
            rw [abs_of_nonneg hcoeff_nonneg]
      _ ≤ ‖x1 n - xStar.1‖ := by
            nlinarith [norm_nonneg (x1 n - xStar.1)]
  -- The second coordinate is unchanged, so the product max norm can only decrease.
  simpa [Prod.norm_def] using
    max_le_max hfst le_rfl

/-- The first-block segment trial point inherits the same radius bound as
the current iterate. -/
lemma two_block_x1_trial_point_distance_le_radius
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (hR :
      ∀ ⦃y : E1 × E2⦄,
        (two_block_alternating_minimization_objective f.toEReal g1 g2) y ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) →
        ‖y - xStar‖ ≤ (R : ℝ))
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖((((1 - t) • x1 n + t • xStar.1), x2 n) : E1 × E2) - xStar‖ ≤ (R : ℝ) := by
  have hiter :=
    twoBlockIteratesMemEffectiveDomainAndInitialSublevel f g1 g2 x1 x2
      htraj hx0 n
  -- First compare to the current iterate, then invoke the given sublevel-radius bound.
  exact
    le_trans
      (two_block_x1_trial_point_distance_le_current_distance
        n ht)
      (hR hiter.2)

/-- Moving only the second block along the segment from `x₂^n` to
`xStar.2` can only shrink the distance to the half-step pair. -/
lemma two_block_x2_trial_point_distance_le_half_step_distance
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖((x1 (n + 1), (1 - t) • x2 n + t • xStar.2) : E1 × E2) - xStar‖ ≤
      ‖two_block_alternating_minimization_half_step x1 x2 n - xStar‖ := by
  rcases ht with ⟨ht_nonneg, ht_le_one⟩
  have hcoeff_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht_le_one
  have hsnd :
      ‖((1 - t) • x2 n + t • xStar.2) - xStar.2‖ ≤ ‖x2 n - xStar.2‖ := by
    have hdisp :
        ((1 - t) • x2 n + t • xStar.2) - xStar.2 =
          (1 - t) • (x2 n - xStar.2) := by
      module
    calc
      ‖((1 - t) • x2 n + t • xStar.2) - xStar.2‖
          = ‖(1 - t) • (x2 n - xStar.2)‖ := by rw [hdisp]
      _ = |1 - t| * ‖x2 n - xStar.2‖ := norm_smul _ _
      _ = (1 - t) * ‖x2 n - xStar.2‖ := by
            rw [abs_of_nonneg hcoeff_nonneg]
      _ ≤ ‖x2 n - xStar.2‖ := by
            nlinarith [norm_nonneg (x2 n - xStar.2)]
  -- The first coordinate is unchanged across the half-step comparison.
  simpa [two_block_alternating_minimization_half_step, Prod.norm_def] using
    max_le_max le_rfl hsnd

/-- The second-block segment trial point inherits the same radius bound as
the half-step pair. -/
lemma two_block_x2_trial_point_distance_le_radius
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (hR :
      ∀ ⦃y : E1 × E2⦄,
        (two_block_alternating_minimization_objective f.toEReal g1 g2) y ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) →
        ‖y - xStar‖ ≤ (R : ℝ))
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖((x1 (n + 1), (1 - t) • x2 n + t • xStar.2) : E1 × E2) - xStar‖ ≤ (R : ℝ) := by
  have hhalf :=
    twoBlockHalfStepMemEffectiveDomainAndInitialSublevel f g1 g2 x1 x2
      htraj hx0 n
  -- First compare to the half-step pair, then invoke the sublevel-radius bound there.
  exact
    le_trans
      (two_block_x2_trial_point_distance_le_half_step_distance
        n ht)
      (hR hhalf.2)

omit [NormedSpace ℝ E1] [NormedSpace ℝ E2] in
/-- The current first-block distance to the optimizer is bounded by the
same initial-sublevel radius as the full pair iterate. -/
lemma two_block_x1_current_first_block_distance_le_radius
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (hR :
      ∀ ⦃y : E1 × E2⦄,
        (two_block_alternating_minimization_objective f.toEReal g1 g2) y ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) →
        ‖y - xStar‖ ≤ (R : ℝ))
    (n : ℕ) :
    ‖xStar.1 - x1 n‖ ≤ (R : ℝ) := by
  have hiter :=
    twoBlockIteratesMemEffectiveDomainAndInitialSublevel f g1 g2 x1 x2
      htraj hx0 n
  have hcoord :
      ‖x1 n - xStar.1‖ ≤ ‖(x1 n, x2 n) - xStar‖ := by
    calc
      ‖x1 n - xStar.1‖
          ≤ max ‖x1 n - xStar.1‖ ‖x2 n - xStar.2‖ := le_max_left _ _
      _ = ‖(x1 n, x2 n) - xStar‖ := by
            simp [Prod.norm_def]
  calc
    ‖xStar.1 - x1 n‖ = ‖x1 n - xStar.1‖ := norm_sub_rev _ _
    _ ≤ ‖(x1 n, x2 n) - xStar‖ := hcoord
    _ ≤ (R : ℝ) := hR hiter.2

/-- The first exact block update has an affine-quadratic gap bound from a segment
trial toward an optimizer, with quadratic coefficient `L1 * R² / 2`. -/
lemma two_block_x1_half_step_gap_le_affine_quadratic
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hxStar : IsMinOn (two_block_alternating_minimization_objective f.toEReal g1 g2) Set.univ xStar)
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal))
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (hR :
      ∀ ⦃y : E1 × E2⦄,
        (two_block_alternating_minimization_objective f.toEReal g1 g2) y ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) →
        ‖y - xStar‖ ≤ (R : ℝ))
    (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let xHalf := two_block_alternating_minimization_half_step x1 x2 n
    (((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal - FOpt) ≤
      (1 - t) * (((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal - FOpt) +
        (((L1 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ))) := by
  let xHalf := two_block_alternating_minimization_half_step x1 x2 n
  let y1 : E1 := (1 - t) • x1 n + t • xStar.1
  have hiter :=
    twoBlockIteratesMemEffectiveDomainAndInitialSublevel f g1 g2 x1 x2
      htraj hx0 n
  have hhalf :=
    twoBlockHalfStepMemEffectiveDomainAndInitialSublevel f g1 g2 x1 x2
      htraj hx0 n
  have hFx_val :
      ((((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal : ℝ) : EReal) = (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n) := by
    -- The current iterate is finite, so its objective is the coercion of its real value.
    exact
      EReal.coe_toReal
        (mem_effective_domain.mp hiter.1).ne
        (two_block_objective_ne_bot (hg1_proper := hproblem.g1_proper)
          (hg2_proper := hproblem.g2_proper) (x1 n, x2 n))
  have hFHalf_val :
      ((((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal : ℝ) : EReal) = (two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf := by
    -- The same finite-value rewrite holds at the half-step iterate.
    exact
      EReal.coe_toReal
        (mem_effective_domain.mp hhalf.1).ne
        (two_block_objective_ne_bot (hg1_proper := hproblem.g1_proper)
          (hg2_proper := hproblem.g2_proper) xHalf)
  have hxStar_mem : xStar ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2) :=
    two_block_optimal_point_mem_effective_domain hFOpt
  have hg1_cur_eff :
      x1 n ∈ effective_domain g1 :=
    @twoBlockFirstPenaltyMemEffectiveDomainOfObjectiveMem _ _ _ _ f g1 g2 hproblem.g1_proper hproblem.g2_proper _ hiter.1
  have hg1_star_eff :
      xStar.1 ∈ effective_domain g1 :=
    @twoBlockFirstPenaltyMemEffectiveDomainOfObjectiveMem _ _ _ _ f g1 g2 hproblem.g1_proper hproblem.g2_proper _ hxStar_mem
  have hg2_cur_eff :
      x2 n ∈ effective_domain g2 :=
    @twoBlockSecondPenaltyMemEffectiveDomainOfObjectiveMem _ _ _ _ f g1 g2 hproblem.g1_proper hproblem.g2_proper _ hiter.1
  have hg1_cur_val :
      (((g1 (x1 n)).toReal : ℝ) : EReal) = g1 (x1 n) :=
    @twoBlockFirstPenaltyEqCoeToRealOfMemEffectiveDomain _ _ _ _ f g1 g2 hproblem.g1_proper hproblem.g2_proper _ hiter.1
  have hg1_star_val :
      (((g1 xStar.1).toReal : ℝ) : EReal) = g1 xStar.1 :=
    @twoBlockFirstPenaltyEqCoeToRealOfMemEffectiveDomain _ _ _ _ f g1 g2 hproblem.g1_proper hproblem.g2_proper _ hxStar_mem
  have hg2_cur_val :
      (((g2 (x2 n)).toReal : ℝ) : EReal) = g2 (x2 n) :=
    @twoBlockSecondPenaltyEqCoeToRealOfMemEffectiveDomain _ _ _ _ f g1 g2 hproblem.g1_proper hproblem.g2_proper _ hiter.1
  have hηstar_ne_bot : (twoBlockX1InactiveMarginal f g2) xStar.1 ≠ ⊥ := by
    -- The optimal witness formula makes the marginal finite from below.
    rw [two_block_x1_inactive_marginal_eq_optimal_witness_value
      (hg1_proper := hproblem.g1_proper) (hg2_proper := hproblem.g2_proper) hxStar hFOpt]
    exact (EReal.add_ne_bot_iff).2 ⟨by simp, hproblem.g2_proper.ne_bot xStar.2⟩
  have hηcur_eq :
      (twoBlockX1InactiveMarginal f g2) (x1 n) = (((f (x1 n, x2 n) : ℝ) : EReal)) + g2 (x2 n) := by
    -- Rewrite the current marginal through the attained current second-block minimizer.
    simpa using @twoBlockX1InactiveMarginalEqCurrentValue _ _ _ _ f g1 g2 x1 x2 n
        hproblem.g1_proper hproblem.g2_proper htraj hx0
  have hηstar_eq :
      (twoBlockX1InactiveMarginal f g2) xStar.1 = (((f xStar : ℝ) : EReal)) + g2 xStar.2 := by
    -- Rewrite the optimal marginal through the optimal second-block witness.
    simpa using two_block_x1_inactive_marginal_eq_optimal_witness_value
      (hg1_proper := hproblem.g1_proper) (hg2_proper := hproblem.g2_proper) hxStar hFOpt
  have hηcur_ne_top : (twoBlockX1InactiveMarginal f g2) (x1 n) ≠ ⊤ := by
    -- The current marginal is the sum of two finite terms.
    rw [hηcur_eq]
    exact
      (EReal.add_ne_top_iff_ne_top_right
        (x := (((f (x1 n, x2 n) : ℝ) : EReal)))
        (y := g2 (x2 n))
        (by simp)
        (by simp)).2
        (mem_effective_domain.mp hg2_cur_eff).ne
  have hηcur_ne_bot : (twoBlockX1InactiveMarginal f g2) (x1 n) ≠ ⊥ := by
    rw [hηcur_eq]
    exact (EReal.add_ne_bot_iff).2 ⟨by simp, hproblem.g2_proper.ne_bot (x2 n)⟩
  have hηstar_ne_top : (twoBlockX1InactiveMarginal f g2) xStar.1 ≠ ⊤ := by
    -- The optimal marginal is also represented by a finite witness value.
    have hg2_star_eff :
        xStar.2 ∈ effective_domain g2 :=
      @twoBlockSecondPenaltyMemEffectiveDomainOfObjectiveMem _ _ _ _ f g1 g2 hproblem.g1_proper hproblem.g2_proper _ hxStar_mem
    rw [hηstar_eq]
    exact
      (EReal.add_ne_top_iff_ne_top_right
        (x := (((f xStar : ℝ) : EReal)))
        (y := g2 xStar.2)
        (by simp)
        (by simp)).2
        (mem_effective_domain.mp hg2_star_eff).ne
  have hηcur_val :
      ((((twoBlockX1InactiveMarginal f g2) (x1 n)).toReal : ℝ) : EReal) = (twoBlockX1InactiveMarginal f g2) (x1 n) := by
    exact EReal.coe_toReal hηcur_ne_top hηcur_ne_bot
  have hηstar_val :
      ((((twoBlockX1InactiveMarginal f g2) xStar.1).toReal : ℝ) : EReal) = (twoBlockX1InactiveMarginal f g2) xStar.1 := by
    exact EReal.coe_toReal hηstar_ne_top hηstar_ne_bot
  have hηcur_real :
      ((twoBlockX1InactiveMarginal f g2) (x1 n)).toReal = f (x1 n, x2 n) + (g2 (x2 n)).toReal := by
    -- Convert the attained current marginal identity to a real equality.
    have htmp := congrArg EReal.toReal hηcur_eq
    rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
      (mem_effective_domain.mp hg2_cur_eff).ne (hproblem.g2_proper.ne_bot (x2 n))] at htmp
    simpa using htmp
  have hcurrent_real :
      ((twoBlockX1InactiveMarginal f g2) (x1 n)).toReal + (g1 (x1 n)).toReal = ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal := by
    -- Reattaching the current active penalty recovers the current full objective.
    have hcurrE :=
      @twoBlockX1InactiveMarginalAddActivePenaltyEqCurrentObjective _ _ _ _ f g1 g2 x1 x2 n
        hproblem.g1_proper hproblem.g2_proper htraj hx0
    have htmp :
        ((((twoBlockX1InactiveMarginal f g2) (x1 n)).toReal + (g1 (x1 n)).toReal : ℝ) : EReal) =
          ((((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal : ℝ) : EReal) := by
      rw [EReal.coe_add, hηcur_val, hg1_cur_val, hFx_val]
      simpa using hcurrE
    exact_mod_cast htmp
  have hopt_real :
      ((twoBlockX1InactiveMarginal f g2) xStar.1).toReal + (g1 xStar.1).toReal ≤ FOpt := by
    -- Reattaching the optimal active penalty compares the marginal value with `FOpt`.
    have hoptE :=
      two_block_x1_inactive_marginal_add_active_penalty_le_optimal_value
        (xStar := xStar) (FOpt := FOpt) hFOpt
    have htmp :
        ((((twoBlockX1InactiveMarginal f g2) xStar.1).toReal + (g1 xStar.1).toReal : ℝ) : EReal) ≤ (FOpt : EReal) := by
      rw [EReal.coe_add, hηstar_val, hg1_star_val]
      simpa using hoptE
    exact_mod_cast htmp
  have hmarg :
      (twoBlockX1InactiveMarginal f g2) xStar.1 ≥
        (twoBlockX1InactiveMarginal f g2) (x1 n) +
          (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) : EReal) := by
    -- Use the support inequality for the attained inactive marginal.
    simpa using
      two_block_x1_partial_infimum_support_at_current_iterate
        htraj hx0 hηstar_ne_bot n
  have hderiv_bound :
      fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) ≤
        ((twoBlockX1InactiveMarginal f g2) xStar.1).toReal - ((twoBlockX1InactiveMarginal f g2) (x1 n)).toReal := by
    -- Rewrite the EReal support inequality into a real derivative bound.
    have hmarg' :
        ((((twoBlockX1InactiveMarginal f g2) (x1 n)).toReal +
              fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) : ℝ) : EReal) ≤
          ((((twoBlockX1InactiveMarginal f g2) xStar.1).toReal : ℝ) : EReal) := by
      calc
        ((((twoBlockX1InactiveMarginal f g2) (x1 n)).toReal +
              fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) : ℝ) : EReal)
            = (twoBlockX1InactiveMarginal f g2) (x1 n) +
                (fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) : EReal) := by
                  rw [EReal.coe_add, hηcur_val]
        _ ≤ (twoBlockX1InactiveMarginal f g2) xStar.1 := hmarg
        _ = ((((twoBlockX1InactiveMarginal f g2) xStar.1).toReal : ℝ) : EReal) := by rw [hηstar_val]
    have hderiv_bound' :
        ((twoBlockX1InactiveMarginal f g2) (x1 n)).toReal +
            fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) ≤
          ((twoBlockX1InactiveMarginal f g2) xStar.1).toReal := by
      exact_mod_cast hmarg'
    linarith
  have hslice_diff :
      DifferentiableAt ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) := by
    -- `L₁`-smoothness makes the frozen first-block slice differentiable at the current iterate.
    exact
      (is_l_smooth_on_iff.mp (hproblem.f_x1_smooth (x2 n))).1
        (x1 n) (by simp)
  have htrial_sub :
      y1 - x1 n = t • (xStar.1 - x1 n) := by
    -- The first-block segment trial point moves from `x₁ⁿ` toward `xStar.1` with weight `t`.
    dsimp [y1]
    module
  have hsmooth_raw :
      f (y1, x2 n) ≤
        f (x1 n, x2 n) +
          fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (y1 - x1 n) +
          ((L1 : ℝ) / 2) * ‖x1 n - y1‖ ^ (2 : ℕ) := by
    -- Apply the smooth upper model on the frozen first-block slice.
    simpa [norm_sub_rev] using
      is_l_smooth_on_univ_fderiv_descent
        (hproblem.f_x1_smooth (x2 n)) (x1 n) y1
  have hsmooth :
      f (y1, x2 n) ≤
        f (x1 n, x2 n) +
          t * fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) +
          ((L1 : ℝ) / 2) * ‖x1 n - y1‖ ^ (2 : ℕ) := by
    -- Normalize the trial displacement to the scalar step `t`.
    rw [htrial_sub, map_smul] at hsmooth_raw
    simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hsmooth_raw
  have hdist_trial :
      ‖x1 n - y1‖ = t * ‖xStar.1 - x1 n‖ := by
    -- The trial displacement is exactly `t` times the current first-block error.
    rw [norm_sub_rev, htrial_sub, norm_smul, Real.norm_of_nonneg ht.1]
  have hfirst_radius :
      ‖xStar.1 - x1 n‖ ≤ (R : ℝ) :=
    two_block_x1_current_first_block_distance_le_radius htraj hx0 hR n
  have hnorm_sq :
      ‖x1 n - y1‖ ^ (2 : ℕ) ≤ t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
    -- The scalar step and the radius bound control the quadratic smoothness term.
    rw [hdist_trial]
    have hmul : t * ‖xStar.1 - x1 n‖ ≤ t * (R : ℝ) :=
      mul_le_mul_of_nonneg_left hfirst_radius ht.1
    have hmul_nonneg : 0 ≤ t * ‖xStar.1 - x1 n‖ := by
      exact mul_nonneg ht.1 (norm_nonneg _)
    have hmulR_nonneg : 0 ≤ t * (R : ℝ) := by
      exact mul_nonneg ht.1 (le_of_lt R.2)
    have hsq : (t * ‖xStar.1 - x1 n‖) ^ (2 : ℕ) ≤ (t * (R : ℝ)) ^ (2 : ℕ) := by
      nlinarith [hmul, hmul_nonneg, hmulR_nonneg]
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hsq
  have hquad_bound :
      ((L1 : ℝ) / 2) * ‖x1 n - y1‖ ^ (2 : ℕ) ≤
        ((L1 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
    -- Multiply the squared-distance bound by the nonnegative smoothness coefficient.
    have hcoef_nonneg : 0 ≤ (L1 : ℝ) / 2 := by
      have hL1_nonneg : 0 ≤ (L1 : ℝ) := le_of_lt L1.2
      nlinarith
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hnorm_sq hcoef_nonneg
  have hscaled_deriv :
      t * fderiv ℝ (fun z1 ↦ f (z1, x2 n)) (x1 n) (xStar.1 - x1 n) ≤
        t * (((twoBlockX1InactiveMarginal f g2) xStar.1).toReal - ((twoBlockX1InactiveMarginal f g2) (x1 n)).toReal) := by
    -- Scale the derivative bound by the nonnegative segment parameter.
    exact mul_le_mul_of_nonneg_left hderiv_bound ht.1
  have hslice_real :
      f (y1, x2 n) + (g2 (x2 n)).toReal ≤
        (1 - t) * ((twoBlockX1InactiveMarginal f g2) (x1 n)).toReal + t * ((twoBlockX1InactiveMarginal f g2) xStar.1).toReal +
          ((L1 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
    -- Reexpress the smooth upper model through the current and optimal marginal values.
    linarith [hsmooth, hscaled_deriv, hηcur_real, hquad_bound]
  have hconv_raw :
      g1 y1 ≤ ((1 - t : ℝ) : EReal) * g1 (x1 n) + (t : EReal) * g1 xStar.1 := by
    -- Convexity of `g₁` controls the trial penalty by the endpoint penalties.
    letI : IsProperExtendedRealFunction g1 := hproblem.g1_proper
    have hseg :=
      (is_convex_function_iff_segment_ineq.mp hproblem.g1_convex)
        xStar.1 hg1_star_eff (x1 n) hg1_cur_eff ht
    simpa [y1, add_assoc, add_left_comm, add_comm] using hseg
  have hconv_rhs_val :
      ((1 - t : ℝ) : EReal) * g1 (x1 n) + (t : EReal) * g1 xStar.1 =
        ((((1 - t) * (g1 (x1 n)).toReal + t * (g1 xStar.1).toReal : ℝ)) : EReal) := by
    -- The convex combination of the two finite endpoint penalties is again finite.
    rw [← hg1_cur_val, ← hg1_star_val, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    simp [mul_comm]
  have hconv_rhs_ne_top :
      ((1 - t : ℝ) : EReal) * g1 (x1 n) + (t : EReal) * g1 xStar.1 ≠ ⊤ := by
    rw [hconv_rhs_val]
    exact EReal.coe_ne_top _
  have hg1_trial_ne_top : g1 y1 ≠ ⊤ := by
    -- The trial penalty lies below a finite convex combination, so it is finite as well.
    intro htop
    have htop_rhs :
        ((1 - t : ℝ) : EReal) * g1 (x1 n) + (t : EReal) * g1 xStar.1 = ⊤ := by
      have : (⊤ : EReal) ≤ ((1 - t : ℝ) : EReal) * g1 (x1 n) + (t : EReal) * g1 xStar.1 := by
        simpa [htop] using hconv_raw
      exact top_unique this
    exact hconv_rhs_ne_top htop_rhs
  have hg1_trial_val :
      (((g1 y1).toReal : ℝ) : EReal) = g1 y1 := by
    exact EReal.coe_toReal hg1_trial_ne_top (hproblem.g1_proper.ne_bot y1)
  have hg1_convex_real :
      (g1 y1).toReal ≤
        (1 - t) * (g1 (x1 n)).toReal + t * (g1 xStar.1).toReal := by
    -- Convert the convex EReal penalty bound into a real inequality.
    have hconv_toReal :
        (g1 y1).toReal ≤
          (((1 - t : ℝ) : EReal) * g1 (x1 n) + (t : EReal) * g1 xStar.1).toReal :=
      EReal.toReal_le_toReal
        hconv_raw
        (hproblem.g1_proper.ne_bot y1)
        hconv_rhs_ne_top
    rw [hconv_rhs_val] at hconv_toReal
    simpa using! hconv_toReal
  have htrial_real :
      f (y1, x2 n) + (g2 (x2 n)).toReal + (g1 y1).toReal ≤
        (1 - t) * ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal + t * FOpt +
          ((L1 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
    -- Combine the smooth-slice estimate, the convex penalty bound, and the current/optimal
    -- reattachment formulas.
    have hsum :
        f (y1, x2 n) + (g2 (x2 n)).toReal + (g1 y1).toReal ≤
          (1 - t) * (((twoBlockX1InactiveMarginal f g2) (x1 n)).toReal + (g1 (x1 n)).toReal) +
            t * (((twoBlockX1InactiveMarginal f g2) xStar.1).toReal + (g1 xStar.1).toReal) +
              ((L1 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
      linarith [hslice_real, hg1_convex_real]
    have hcurrent_scaled :
        (1 - t) * (((twoBlockX1InactiveMarginal f g2) (x1 n)).toReal + (g1 (x1 n)).toReal) =
          (1 - t) * ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal := by
      rw [hcurrent_real]
    have hopt_scaled :
        t * (((twoBlockX1InactiveMarginal f g2) xStar.1).toReal + (g1 xStar.1).toReal) ≤ t * FOpt := by
      exact mul_le_mul_of_nonneg_left hopt_real ht.1
    calc
      f (y1, x2 n) + (g2 (x2 n)).toReal + (g1 y1).toReal
          ≤ (1 - t) * (((twoBlockX1InactiveMarginal f g2) (x1 n)).toReal + (g1 (x1 n)).toReal) +
              t * (((twoBlockX1InactiveMarginal f g2) xStar.1).toReal + (g1 xStar.1).toReal) +
                ((L1 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := hsum
      _ = (1 - t) * ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal +
            t * (((twoBlockX1InactiveMarginal f g2) xStar.1).toReal + (g1 xStar.1).toReal) +
              ((L1 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
            rw [hcurrent_scaled]
      _ ≤ (1 - t) * ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal + t * FOpt +
            ((L1 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
            linarith
  have htrial_val :
      (two_block_alternating_minimization_objective f.toEReal g1 g2) (y1, x2 n) =
        (((f (y1, x2 n) + (g2 (x2 n)).toReal + (g1 y1).toReal : ℝ)) : EReal) := by
    -- The trial objective is finite, so rewrite it as a real-valued sum.
    rw [two_block_alternating_minimization_objective_apply, ← hg1_trial_val, ← hg2_cur_val]
    simp [add_left_comm, add_comm]
  have hmin :
      (two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (y1, x2 n) := by
    -- Exact minimization of the first-block subproblem compares the half-step against the trial
    -- segment point.
    have hstep :
        IsMinOn
          (two_block_alternating_minimization_x1_objective f.toEReal g1 g2 (x2 n))
          Set.univ
          (x1 (n + 1)) := by
      simpa [Nat.succ_eq_add_one] using htraj.step_x1 n
    simpa [xHalf, two_block_alternating_minimization_half_step] using
      (isMinOn_iff.mp hstep) y1 (by simp)
  have hboundE :
      ((((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal : ℝ) : EReal) ≤
        (((1 - t) * ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal + t * FOpt +
            ((L1 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) : ℝ) : EReal) := by
    -- Transport the exact-minimization comparison through the finite real trial bound.
    rw [hFHalf_val]
    exact le_trans hmin <| by
      rw [htrial_val]
      exact EReal.coe_le_coe htrial_real
  have hbound :
      ((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal ≤
        (1 - t) * ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal + t * FOpt +
          ((L1 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
    exact_mod_cast hboundE
  -- Rearranging the affine upper bound gives the displayed half-step gap estimate.
  linarith

/-- The second exact block update has an affine-quadratic gap bound from a segment
trial based at the half-step, with quadratic coefficient `L2 * R² / 2`. -/
lemma two_block_x2_next_gap_le_affine_quadratic
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hxStar : IsMinOn (two_block_alternating_minimization_objective f.toEReal g1 g2) Set.univ xStar)
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal))
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (hR :
      ∀ ⦃y : E1 × E2⦄,
        (two_block_alternating_minimization_objective f.toEReal g1 g2) y ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) →
        ‖y - xStar‖ ≤ (R : ℝ))
    (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let xHalf := two_block_alternating_minimization_half_step x1 x2 n
    (((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal - FOpt) ≤
      (1 - t) * (((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal - FOpt) +
        (((L2 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ))) := by
  let xHalf := two_block_alternating_minimization_half_step x1 x2 n
  let y2 : E2 := (1 - t) • x2 n + t • xStar.2
  have hhalf :=
    twoBlockHalfStepMemEffectiveDomainAndInitialSublevel f g1 g2 x1 x2
      htraj hx0 n
  have hnext :=
    twoBlockIteratesMemEffectiveDomainAndInitialSublevel f g1 g2 x1 x2
      htraj hx0 (n + 1)
  have hFHalf_val :
      ((((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal : ℝ) : EReal) = (two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf := by
    -- The half-step objective is finite.
    exact
      EReal.coe_toReal
        (mem_effective_domain.mp hhalf.1).ne
        (two_block_objective_ne_bot (hg1_proper := hproblem.g1_proper)
          (hg2_proper := hproblem.g2_proper) xHalf)
  have hFNext_val :
      ((((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal : ℝ) : EReal) = (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1)) := by
    -- The next iterate objective is finite as well.
    exact
      EReal.coe_toReal
        (mem_effective_domain.mp hnext.1).ne
        (two_block_objective_ne_bot (hg1_proper := hproblem.g1_proper)
          (hg2_proper := hproblem.g2_proper) (x1 (n + 1), x2 (n + 1)))
  have hxStar_mem : xStar ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2) :=
    two_block_optimal_point_mem_effective_domain hFOpt
  have hg2_cur_eff :
      x2 n ∈ effective_domain g2 :=
    @twoBlockSecondPenaltyMemEffectiveDomainOfObjectiveMem _ _ _ _ f g1 g2 hproblem.g1_proper hproblem.g2_proper _ hhalf.1
  have hg2_star_eff :
      xStar.2 ∈ effective_domain g2 :=
    @twoBlockSecondPenaltyMemEffectiveDomainOfObjectiveMem _ _ _ _ f g1 g2 hproblem.g1_proper hproblem.g2_proper _ hxStar_mem
  have hg1_half_eff :
      x1 (n + 1) ∈ effective_domain g1 :=
    @twoBlockFirstPenaltyMemEffectiveDomainOfObjectiveMem _ _ _ _ f g1 g2 hproblem.g1_proper hproblem.g2_proper _ hhalf.1
  have hg2_cur_val :
      (((g2 (x2 n)).toReal : ℝ) : EReal) = g2 (x2 n) := by
    simpa [xHalf, two_block_alternating_minimization_half_step] using
      @twoBlockSecondPenaltyEqCoeToRealOfMemEffectiveDomain _ _ _ _ f g1 g2 hproblem.g1_proper hproblem.g2_proper _ hhalf.1
  have hg2_star_val :
      (((g2 xStar.2).toReal : ℝ) : EReal) = g2 xStar.2 :=
    @twoBlockSecondPenaltyEqCoeToRealOfMemEffectiveDomain _ _ _ _ f g1 g2 hproblem.g1_proper hproblem.g2_proper _ hxStar_mem
  have hg1_half_val :
      (((g1 (x1 (n + 1))).toReal : ℝ) : EReal) = g1 (x1 (n + 1)) := by
    simpa [xHalf, two_block_alternating_minimization_half_step] using
      @twoBlockFirstPenaltyEqCoeToRealOfMemEffectiveDomain _ _ _ _ f g1 g2 hproblem.g1_proper hproblem.g2_proper _ hhalf.1
  have hηstar_ne_bot : (twoBlockX2InactiveMarginal f g1) xStar.2 ≠ ⊥ := by
    -- The optimal witness representation also makes the second inactive marginal finite below.
    rw [two_block_x2_inactive_marginal_eq_optimal_witness_value
      (hg1_proper := hproblem.g1_proper) (hg2_proper := hproblem.g2_proper) hxStar hFOpt]
    exact (EReal.add_ne_bot_iff).2 ⟨by simp, hproblem.g1_proper.ne_bot xStar.1⟩
  have hηcur_eq :
      (twoBlockX2InactiveMarginal f g1) (x2 n) = (((f (x1 (n + 1), x2 n) : ℝ) : EReal)) + g1 (x1 (n + 1)) := by
    -- Rewrite the half-step inactive marginal through the attained first-block witness.
    simpa using @twoBlockX2InactiveMarginalEqCurrentValue _ _ _ _ f g1 g2 x1 x2 n
        hproblem.g1_proper hproblem.g2_proper htraj hx0
  have hηstar_eq :
      (twoBlockX2InactiveMarginal f g1) xStar.2 = (((f xStar : ℝ) : EReal)) + g1 xStar.1 := by
    -- Rewrite the optimal second inactive marginal through the optimal first-block witness.
    simpa using two_block_x2_inactive_marginal_eq_optimal_witness_value
      (hg1_proper := hproblem.g1_proper) (hg2_proper := hproblem.g2_proper) hxStar hFOpt
  have hηcur_ne_top : (twoBlockX2InactiveMarginal f g1) (x2 n) ≠ ⊤ := by
    -- The half-step inactive marginal is represented by finite data.
    rw [hηcur_eq]
    exact
      (EReal.add_ne_top_iff_ne_top_right
        (x := (((f (x1 (n + 1), x2 n) : ℝ) : EReal)))
        (y := g1 (x1 (n + 1)))
        (by simp)
        (by simp)).2
        (mem_effective_domain.mp hg1_half_eff).ne
  have hηcur_ne_bot : (twoBlockX2InactiveMarginal f g1) (x2 n) ≠ ⊥ := by
    rw [hηcur_eq]
    exact (EReal.add_ne_bot_iff).2 ⟨by simp, hproblem.g1_proper.ne_bot (x1 (n + 1))⟩
  have hηstar_ne_top : (twoBlockX2InactiveMarginal f g1) xStar.2 ≠ ⊤ := by
    have hg1_star_eff :
        xStar.1 ∈ effective_domain g1 :=
      @twoBlockFirstPenaltyMemEffectiveDomainOfObjectiveMem _ _ _ _ f g1 g2 hproblem.g1_proper hproblem.g2_proper _ hxStar_mem
    rw [hηstar_eq]
    exact
      (EReal.add_ne_top_iff_ne_top_right
        (x := (((f xStar : ℝ) : EReal)))
        (y := g1 xStar.1)
        (by simp)
        (by simp)).2
        (mem_effective_domain.mp hg1_star_eff).ne
  have hηcur_val :
      ((((twoBlockX2InactiveMarginal f g1) (x2 n)).toReal : ℝ) : EReal) = (twoBlockX2InactiveMarginal f g1) (x2 n) := by
    exact EReal.coe_toReal hηcur_ne_top hηcur_ne_bot
  have hηstar_val :
      ((((twoBlockX2InactiveMarginal f g1) xStar.2).toReal : ℝ) : EReal) = (twoBlockX2InactiveMarginal f g1) xStar.2 := by
    exact EReal.coe_toReal hηstar_ne_top hηstar_ne_bot
  have hηcur_real :
      ((twoBlockX2InactiveMarginal f g1) (x2 n)).toReal = f (x1 (n + 1), x2 n) + (g1 (x1 (n + 1))).toReal := by
    -- Convert the attained half-step marginal identity to a real equality.
    have htmp := congrArg EReal.toReal hηcur_eq
    rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
      (mem_effective_domain.mp hg1_half_eff).ne
      (hproblem.g1_proper.ne_bot (x1 (n + 1)))] at htmp
    simpa using htmp
  have hhalf_real :
      ((twoBlockX2InactiveMarginal f g1) (x2 n)).toReal + (g2 (x2 n)).toReal = ((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal := by
    -- Reattaching the inactive penalty recovers the half-step objective.
    have hcurrE :=
      @twoBlockX2InactiveMarginalAddInactivePenaltyEqHalfStepObjective _ _ _ _ f g1 g2 x1 x2 n
        hproblem.g1_proper hproblem.g2_proper htraj hx0
    have htmp :
        ((((twoBlockX2InactiveMarginal f g1) (x2 n)).toReal + (g2 (x2 n)).toReal : ℝ) : EReal) =
          ((((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal : ℝ) : EReal) := by
      rw [EReal.coe_add, hηcur_val, hg2_cur_val, hFHalf_val]
      simpa [xHalf] using hcurrE
    exact_mod_cast htmp
  have hopt_real :
      ((twoBlockX2InactiveMarginal f g1) xStar.2).toReal + (g2 xStar.2).toReal ≤ FOpt := by
    -- The optimal reattachment bounds the second inactive marginal by `FOpt`.
    have hoptE :=
      two_block_x2_inactive_marginal_add_inactive_penalty_le_optimal_value
        (xStar := xStar) (FOpt := FOpt) hFOpt
    have htmp :
        ((((twoBlockX2InactiveMarginal f g1) xStar.2).toReal + (g2 xStar.2).toReal : ℝ) : EReal) ≤ (FOpt : EReal) := by
      rw [EReal.coe_add, hηstar_val, hg2_star_val]
      simpa using hoptE
    exact_mod_cast htmp
  have hmarg :
      (twoBlockX2InactiveMarginal f g1) xStar.2 ≥
        (twoBlockX2InactiveMarginal f g1) (x2 n) +
          (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) : EReal) := by
    -- Use the support inequality for the attained half-step marginal.
    simpa using
      two_block_x2_partial_infimum_support_at_half_step
        htraj hx0 hηstar_ne_bot n
  have hderiv_bound :
      fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) ≤
        ((twoBlockX2InactiveMarginal f g1) xStar.2).toReal - ((twoBlockX2InactiveMarginal f g1) (x2 n)).toReal := by
    -- Convert the EReal support inequality into a real derivative bound.
    have hmarg' :
        ((((twoBlockX2InactiveMarginal f g1) (x2 n)).toReal +
              fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) : ℝ) : EReal) ≤
          ((((twoBlockX2InactiveMarginal f g1) xStar.2).toReal : ℝ) : EReal) := by
      calc
        ((((twoBlockX2InactiveMarginal f g1) (x2 n)).toReal +
              fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) : ℝ) : EReal)
            = (twoBlockX2InactiveMarginal f g1) (x2 n) +
                (fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) : EReal) := by
                  rw [EReal.coe_add, hηcur_val]
        _ ≤ (twoBlockX2InactiveMarginal f g1) xStar.2 := hmarg
        _ = ((((twoBlockX2InactiveMarginal f g1) xStar.2).toReal : ℝ) : EReal) := by rw [hηstar_val]
    have hderiv_bound' :
        ((twoBlockX2InactiveMarginal f g1) (x2 n)).toReal +
            fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) ≤
          ((twoBlockX2InactiveMarginal f g1) xStar.2).toReal := by
      exact_mod_cast hmarg'
    linarith
  have hslice_diff :
      DifferentiableAt ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) := by
    -- `L₂`-smoothness makes the frozen second-block slice differentiable at the half-step base.
    exact
      (is_l_smooth_on_iff.mp (hproblem.f_x2_smooth (x1 (n + 1)))).1
        (x2 n) (by simp)
  have htrial_sub :
      y2 - x2 n = t • (xStar.2 - x2 n) := by
    -- The second-block segment trial point moves from `x₂ⁿ` toward `xStar.2` with weight `t`.
    dsimp [y2]
    module
  have hsmooth_raw :
      f (x1 (n + 1), y2) ≤
        f (x1 (n + 1), x2 n) +
          fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (y2 - x2 n) +
          ((L2 : ℝ) / 2) * ‖x2 n - y2‖ ^ (2 : ℕ) := by
    -- Apply the smooth upper model on the frozen second-block slice.
    simpa [norm_sub_rev] using
      is_l_smooth_on_univ_fderiv_descent
        (hproblem.f_x2_smooth (x1 (n + 1))) (x2 n) y2
  have hsmooth :
      f (x1 (n + 1), y2) ≤
        f (x1 (n + 1), x2 n) +
          t * fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) +
          ((L2 : ℝ) / 2) * ‖x2 n - y2‖ ^ (2 : ℕ) := by
    -- Normalize the trial displacement to the scalar step `t`.
    rw [htrial_sub, map_smul] at hsmooth_raw
    simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hsmooth_raw
  have hdist_trial :
      ‖x2 n - y2‖ = t * ‖xStar.2 - x2 n‖ := by
    -- The second-block trial displacement is again exactly scaled by `t`.
    rw [norm_sub_rev, htrial_sub, norm_smul, Real.norm_of_nonneg ht.1]
  have hsecond_radius :
      ‖xStar.2 - x2 n‖ ≤ (R : ℝ) := by
    -- The half-step pair already lies in the initial sublevel, so the second coordinate is within
    -- the same radius.
    have hcoord :
        ‖x2 n - xStar.2‖ ≤ ‖xHalf - xStar‖ := by
      calc
        ‖x2 n - xStar.2‖
            ≤ max ‖x1 (n + 1) - xStar.1‖ ‖x2 n - xStar.2‖ := le_max_right _ _
        _ = ‖xHalf - xStar‖ := by
              simp [xHalf, two_block_alternating_minimization_half_step, Prod.norm_def]
    calc
      ‖xStar.2 - x2 n‖ = ‖x2 n - xStar.2‖ := norm_sub_rev _ _
      _ ≤ ‖xHalf - xStar‖ := hcoord
      _ ≤ (R : ℝ) := hR hhalf.2
  have hnorm_sq :
      ‖x2 n - y2‖ ^ (2 : ℕ) ≤ t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
    -- The same scalar-step and radius control bounds the quadratic term on the second block.
    rw [hdist_trial]
    have hmul : t * ‖xStar.2 - x2 n‖ ≤ t * (R : ℝ) :=
      mul_le_mul_of_nonneg_left hsecond_radius ht.1
    have hmul_nonneg : 0 ≤ t * ‖xStar.2 - x2 n‖ := by
      exact mul_nonneg ht.1 (norm_nonneg _)
    have hmulR_nonneg : 0 ≤ t * (R : ℝ) := by
      exact mul_nonneg ht.1 (le_of_lt R.2)
    have hsq : (t * ‖xStar.2 - x2 n‖) ^ (2 : ℕ) ≤ (t * (R : ℝ)) ^ (2 : ℕ) := by
      nlinarith [hmul, hmul_nonneg, hmulR_nonneg]
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hsq
  have hquad_bound :
      ((L2 : ℝ) / 2) * ‖x2 n - y2‖ ^ (2 : ℕ) ≤
        ((L2 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
    -- Multiply the squared-distance bound by the nonnegative `L₂ / 2` coefficient.
    have hcoef_nonneg : 0 ≤ (L2 : ℝ) / 2 := by
      have hL2_nonneg : 0 ≤ (L2 : ℝ) := le_of_lt L2.2
      nlinarith
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hnorm_sq hcoef_nonneg
  have hscaled_deriv :
      t * fderiv ℝ (fun z2 ↦ f (x1 (n + 1), z2)) (x2 n) (xStar.2 - x2 n) ≤
        t * (((twoBlockX2InactiveMarginal f g1) xStar.2).toReal - ((twoBlockX2InactiveMarginal f g1) (x2 n)).toReal) := by
    -- Scale the derivative bound by the nonnegative segment parameter.
    exact mul_le_mul_of_nonneg_left hderiv_bound ht.1
  have hslice_real :
      f (x1 (n + 1), y2) + (g1 (x1 (n + 1))).toReal ≤
        (1 - t) * ((twoBlockX2InactiveMarginal f g1) (x2 n)).toReal + t * ((twoBlockX2InactiveMarginal f g1) xStar.2).toReal +
          ((L2 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
    -- Reexpress the smooth upper model through the current and optimal second inactive marginals.
    linarith [hsmooth, hscaled_deriv, hηcur_real, hquad_bound]
  have hconv_raw :
      g2 y2 ≤ ((1 - t : ℝ) : EReal) * g2 (x2 n) + (t : EReal) * g2 xStar.2 := by
    -- Convexity of `g₂` controls the second-block trial penalty.
    letI : IsProperExtendedRealFunction g2 := hproblem.g2_proper
    have hseg :=
      (is_convex_function_iff_segment_ineq.mp hproblem.g2_convex)
        xStar.2 hg2_star_eff (x2 n) hg2_cur_eff ht
    simpa [y2, add_assoc, add_left_comm, add_comm] using hseg
  have hconv_rhs_val :
      ((1 - t : ℝ) : EReal) * g2 (x2 n) + (t : EReal) * g2 xStar.2 =
        ((((1 - t) * (g2 (x2 n)).toReal + t * (g2 xStar.2).toReal : ℝ)) : EReal) := by
    -- The convex combination of the finite endpoint penalties is finite.
    rw [← hg2_cur_val, ← hg2_star_val, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    simp [mul_comm]
  have hconv_rhs_ne_top :
      ((1 - t : ℝ) : EReal) * g2 (x2 n) + (t : EReal) * g2 xStar.2 ≠ ⊤ := by
    rw [hconv_rhs_val]
    exact EReal.coe_ne_top _
  have hg2_trial_ne_top : g2 y2 ≠ ⊤ := by
    -- The trial inactive penalty lies below a finite convex combination.
    intro htop
    have htop_rhs :
        ((1 - t : ℝ) : EReal) * g2 (x2 n) + (t : EReal) * g2 xStar.2 = ⊤ := by
      have : (⊤ : EReal) ≤ ((1 - t : ℝ) : EReal) * g2 (x2 n) + (t : EReal) * g2 xStar.2 := by
        simpa [htop] using hconv_raw
      exact top_unique this
    exact hconv_rhs_ne_top htop_rhs
  have hg2_trial_val :
      (((g2 y2).toReal : ℝ) : EReal) = g2 y2 := by
    exact EReal.coe_toReal hg2_trial_ne_top (hproblem.g2_proper.ne_bot y2)
  have hg2_convex_real :
      (g2 y2).toReal ≤
        (1 - t) * (g2 (x2 n)).toReal + t * (g2 xStar.2).toReal := by
    -- Convert the convex EReal penalty bound into a real inequality.
    have hconv_toReal :
        (g2 y2).toReal ≤
          (((1 - t : ℝ) : EReal) * g2 (x2 n) + (t : EReal) * g2 xStar.2).toReal :=
      EReal.toReal_le_toReal
        hconv_raw
        (hproblem.g2_proper.ne_bot y2)
        hconv_rhs_ne_top
    rw [hconv_rhs_val] at hconv_toReal
    simpa using! hconv_toReal
  have htrial_real :
      f (x1 (n + 1), y2) + (g1 (x1 (n + 1))).toReal + (g2 y2).toReal ≤
        (1 - t) * ((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal + t * FOpt +
          ((L2 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
    -- Combine the smooth-slice estimate, the convex penalty bound, and the half-step/optimal
    -- reattachment formulas.
    have hsum :
        f (x1 (n + 1), y2) + (g1 (x1 (n + 1))).toReal + (g2 y2).toReal ≤
          (1 - t) * (((twoBlockX2InactiveMarginal f g1) (x2 n)).toReal + (g2 (x2 n)).toReal) +
            t * (((twoBlockX2InactiveMarginal f g1) xStar.2).toReal + (g2 xStar.2).toReal) +
              ((L2 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
      linarith [hslice_real, hg2_convex_real]
    have hhalf_scaled :
        (1 - t) * (((twoBlockX2InactiveMarginal f g1) (x2 n)).toReal + (g2 (x2 n)).toReal) =
          (1 - t) * ((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal := by
      rw [hhalf_real]
    have hopt_scaled :
        t * (((twoBlockX2InactiveMarginal f g1) xStar.2).toReal + (g2 xStar.2).toReal) ≤ t * FOpt := by
      exact mul_le_mul_of_nonneg_left hopt_real ht.1
    calc
      f (x1 (n + 1), y2) + (g1 (x1 (n + 1))).toReal + (g2 y2).toReal
          ≤ (1 - t) * (((twoBlockX2InactiveMarginal f g1) (x2 n)).toReal + (g2 (x2 n)).toReal) +
              t * (((twoBlockX2InactiveMarginal f g1) xStar.2).toReal + (g2 xStar.2).toReal) +
                ((L2 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := hsum
      _ = (1 - t) * ((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal +
            t * (((twoBlockX2InactiveMarginal f g1) xStar.2).toReal + (g2 xStar.2).toReal) +
              ((L2 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
            rw [hhalf_scaled]
      _ ≤ (1 - t) * ((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal + t * FOpt +
            ((L2 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
            linarith
  have htrial_val :
      (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), y2) =
        (((f (x1 (n + 1), y2) + (g1 (x1 (n + 1))).toReal + (g2 y2).toReal : ℝ)) : EReal) := by
    -- The trial objective is finite, so rewrite it as a real-valued sum.
    rw [two_block_alternating_minimization_objective_apply, ← hg1_half_val, ← hg2_trial_val]
    simp [add_left_comm, add_comm]
  have hmin :
      (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1)) ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), y2) := by
    -- Exact minimization of the second-block subproblem compares the next iterate against the
    -- second-block segment trial point.
    have hstep :
        IsMinOn
          (two_block_alternating_minimization_x2_objective f.toEReal g1 g2 (x1 (n + 1)))
          Set.univ
          (x2 (n + 1)) := by
      simpa [Nat.succ_eq_add_one] using htraj.step_x2 n
    simpa [two_block_alternating_minimization_objective_apply, add_assoc, add_left_comm, add_comm]
      using (isMinOn_iff.mp hstep) y2 (by simp)
  have hboundE :
      ((((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal : ℝ) : EReal) ≤
        (((1 - t) * ((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal + t * FOpt +
            ((L2 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) : ℝ) : EReal) := by
    -- Transport the exact-minimization comparison through the finite real trial bound.
    rw [hFNext_val]
    exact le_trans hmin <| by
      rw [htrial_val]
      exact EReal.coe_le_coe htrial_real
  have hbound :
      ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal ≤
        (1 - t) * ((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal + t * FOpt +
          ((L2 : ℝ) / 2) * t ^ (2 : ℕ) * ((R : ℝ) ^ (2 : ℕ)) := by
    exact_mod_cast hboundE
  -- Rearranging the affine upper bound gives the displayed next-iterate gap estimate.
  linarith

/-- Optimizing an affine-quadratic upper bound
`a ≤ (1 - t) b + c t^2` over `t ∈ [0, 1]` yields the quadratic-gap lower bound
`b - a ≥ a^2 / (4 c)` when `c > 0` and `a ≥ 0`. -/
private lemma twoBlockAffineQuadraticGap_of_segmentUpperBound
    {a b c : ℝ}
    (hc : 0 < c)
    (ha_nonneg : 0 ≤ a)
    (hbound :
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        a ≤ (1 - t) * b + c * t ^ (2 : ℕ)) :
    b - a ≥ a ^ (2 : ℕ) / (4 * c) := by
  have hba : a ≤ b := by
    simpa using hbound (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have hac : a ≤ c := by
    simpa using hbound (by simp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  let t : ℝ := a / (2 * c)
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht_le_one : t ≤ 1 := by
    have htwo : a ≤ 2 * c := by
      nlinarith [hac, hc]
    have hden_pos : 0 < 2 * c := by positivity
    exact (div_le_iff₀ hden_pos).2 <| by
      simpa [t] using htwo
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_nonneg, ht_le_one⟩
  have hstep : a ≤ (1 - t) * b + c * t ^ (2 : ℕ) := hbound ht
  have htb : -t * b ≤ -t * a := by
    have hmul := mul_le_mul_of_nonneg_left hba ht_nonneg
    linarith
  have hstep' : a ≤ b - t * a + c * t ^ (2 : ℕ) := by
    linarith
  have hrewrite :
      b - t * a + c * t ^ (2 : ℕ) = b - a ^ (2 : ℕ) / (4 * c) := by
    have hc_ne : c ≠ 0 := hc.ne'
    dsimp [t]
    field_simp [hc_ne]
    ring
  rw [hrewrite] at hstep'
  linarith

/-- The first exact block update decreases the objective gap by at least the square
of the half-step gap divided by `2 * L1 * R²`. -/
lemma two_block_x1_half_step_quadratic_gap
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hxStar : IsMinOn (two_block_alternating_minimization_objective f.toEReal g1 g2) Set.univ xStar)
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal))
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (hR :
      ∀ ⦃y : E1 × E2⦄,
        (two_block_alternating_minimization_objective f.toEReal g1 g2) y ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) →
        ‖y - xStar‖ ≤ (R : ℝ))
    (n : ℕ) :
    let xHalf := two_block_alternating_minimization_half_step x1 x2 n
    (((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal - FOpt) - (((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal - FOpt) ≥
      (1 / (2 * (L1 : ℝ) * ((R : ℝ) ^ (2 : ℕ)))) *
        ((((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal - FOpt) ^ (2 : ℕ)) := by
  let xHalf := two_block_alternating_minimization_half_step x1 x2 n
  let a : ℝ := ((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal - FOpt
  let b : ℝ := ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal - FOpt
  let c : ℝ := ((L1 : ℝ) / 2) * ((R : ℝ) ^ (2 : ℕ))
  have ha_nonneg : 0 ≤ a := by
    -- The half-step objective still lies above the optimal value.
    have hhalf :=
      twoBlockHalfStepMemEffectiveDomainAndInitialSublevel f g1 g2 x1 x2
        htraj hx0 n
    have hFHalf_val :
        ((((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal : ℝ) : EReal) = (two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf := by
      exact
        EReal.coe_toReal
          (mem_effective_domain.mp hhalf.1).ne
          (two_block_objective_ne_bot (hg1_proper := hproblem.g1_proper)
          (hg2_proper := hproblem.g2_proper) xHalf)
    have hFOpt_le :
        (FOpt : EReal) ≤ ((((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal : ℝ) : EReal) := by
      calc
        (FOpt : EReal) = (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar := by simpa using hFOpt.symm
        _ ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf := (isMinOn_iff.mp hxStar) xHalf (by simp)
        _ = ((((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal : ℝ) : EReal) := hFHalf_val.symm
    have hFOpt_le_real : FOpt ≤ ((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal := by
      exact_mod_cast hFOpt_le
    simpa [a] using sub_nonneg.mpr hFOpt_le_real
  have hc : 0 < c := by
    -- The affine-quadratic coefficient is strictly positive.
    have hL1_pos : 0 < (L1 : ℝ) := L1.2
    have hR_sq_pos : 0 < ((R : ℝ) ^ (2 : ℕ)) := by
      simpa [pow_two] using sq_pos_of_pos (show 0 < (R : ℝ) from R.2)
    dsimp [c]
    nlinarith
  have hbound :
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        a ≤ (1 - t) * b + c * t ^ (2 : ℕ) := by
    intro t ht
    -- The affine-quadratic half-step estimate provides the hypothesis for the scalar optimizer.
    simpa [a, b, c, xHalf, mul_assoc, mul_left_comm, mul_comm] using
      two_block_x1_half_step_gap_le_affine_quadratic
        htraj hxStar hFOpt hx0 hR n t ht
  have hgap :
      b - a ≥ a ^ (2 : ℕ) / (4 * c) :=
    twoBlockAffineQuadraticGap_of_segmentUpperBound hc ha_nonneg hbound
  have hcoeff :
      a ^ (2 : ℕ) / (4 * c) =
        (1 / (2 * (L1 : ℝ) * ((R : ℝ) ^ (2 : ℕ)))) * (a ^ (2 : ℕ)) := by
    have hc_ne : c ≠ 0 := hc.ne'
    dsimp [c]
    field_simp [hc_ne]
    ring
  rw [hcoeff] at hgap
  -- Re-expand the scalar variables to recover the first-block quadratic-gap estimate.
  simpa [a, b, xHalf]
    using hgap

/-- The second exact block update decreases the half-step gap by at least the square
of the next full-step gap divided by `2 * L2 * R²`. -/
lemma two_block_x2_next_step_quadratic_gap
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hxStar : IsMinOn (two_block_alternating_minimization_objective f.toEReal g1 g2) Set.univ xStar)
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal))
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (hR :
      ∀ ⦃y : E1 × E2⦄,
        (two_block_alternating_minimization_objective f.toEReal g1 g2) y ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) →
        ‖y - xStar‖ ≤ (R : ℝ))
    (n : ℕ) :
    let xHalf := two_block_alternating_minimization_half_step x1 x2 n
    (((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal - FOpt) - (((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal - FOpt) ≥
      (1 / (2 * (L2 : ℝ) * ((R : ℝ) ^ (2 : ℕ)))) *
        ((((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal - FOpt) ^ (2 : ℕ)) := by
  let xHalf := two_block_alternating_minimization_half_step x1 x2 n
  let a : ℝ := ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal - FOpt
  let b : ℝ := ((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal - FOpt
  let c : ℝ := ((L2 : ℝ) / 2) * ((R : ℝ) ^ (2 : ℕ))
  have ha_nonneg : 0 ≤ a := by
    -- The next iterate objective also lies above the optimal value.
    exact two_block_objective_gap_nonneg_of_problem htraj hxStar hFOpt hx0 (n + 1)
  have hc : 0 < c := by
    -- The second affine-quadratic coefficient is strictly positive.
    have hL2_pos : 0 < (L2 : ℝ) := L2.2
    have hR_sq_pos : 0 < ((R : ℝ) ^ (2 : ℕ)) := by
      simpa [pow_two] using sq_pos_of_pos (show 0 < (R : ℝ) from R.2)
    dsimp [c]
    nlinarith
  have hbound :
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        a ≤ (1 - t) * b + c * t ^ (2 : ℕ) := by
    intro t ht
    -- The symmetric affine-quadratic next-iterate estimate feeds the same scalar optimizer.
    simpa [a, b, c, xHalf, mul_assoc, mul_left_comm, mul_comm] using
      two_block_x2_next_gap_le_affine_quadratic
        htraj hxStar hFOpt hx0 hR n t ht
  have hgap :
      b - a ≥ a ^ (2 : ℕ) / (4 * c) :=
    twoBlockAffineQuadraticGap_of_segmentUpperBound hc ha_nonneg hbound
  have hcoeff :
      a ^ (2 : ℕ) / (4 * c) =
        (1 / (2 * (L2 : ℝ) * ((R : ℝ) ^ (2 : ℕ)))) * (a ^ (2 : ℕ)) := by
    have hc_ne : c ≠ 0 := hc.ne'
    dsimp [c]
    field_simp [hc_ne]
    ring
  rw [hcoeff] at hgap
  -- Re-expand the scalar variables to recover the symmetric quadratic-gap statement.
  simpa [a, b, xHalf]
    using hgap

/-- The full two-block step decreases the objective gap by at least the square of the
next iterate gap divided by `2 * min L1 L2 * R²`. -/
lemma two_block_objective_gap_quadratic_recurrence
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hxStar : IsMinOn (two_block_alternating_minimization_objective f.toEReal g1 g2) Set.univ xStar)
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal))
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (hR :
      ∀ ⦃y : E1 × E2⦄,
        (two_block_alternating_minimization_objective f.toEReal g1 g2) y ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) →
        ‖y - xStar‖ ≤ (R : ℝ))
    (n : ℕ) :
    (((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal - FOpt) - (((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal - FOpt) ≥
      (1 / (2 * min (L1 : ℝ) (L2 : ℝ) * ((R : ℝ) ^ (2 : ℕ)))) *
        ((((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal - FOpt) ^ (2 : ℕ)) := by
  let xHalf := two_block_alternating_minimization_half_step x1 x2 n
  let gapCurrent : ℝ := ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal - FOpt
  let gapHalf : ℝ := ((two_block_alternating_minimization_objective f.toEReal g1 g2) xHalf).toReal - FOpt
  let gapNext : ℝ := ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal - FOpt
  let c1 : ℝ := 1 / (2 * (L1 : ℝ) * ((R : ℝ) ^ (2 : ℕ)))
  let c2 : ℝ := 1 / (2 * (L2 : ℝ) * ((R : ℝ) ^ (2 : ℕ)))
  have h1 :
      gapCurrent - gapHalf ≥ c1 * gapHalf ^ (2 : ℕ) := by
    -- This is the first-block quadratic-gap estimate.
    simpa [gapCurrent, gapHalf, c1, xHalf] using
      two_block_x1_half_step_quadratic_gap htraj hxStar hFOpt hx0 hR n
  have h2 :
      gapHalf - gapNext ≥ c2 * gapNext ^ (2 : ℕ) := by
    -- This is the second-block quadratic-gap estimate.
    simpa [gapHalf, gapNext, c2, xHalf] using
      two_block_x2_next_step_quadratic_gap htraj hxStar hFOpt hx0 hR n
  have hmono :
      gapNext ≤ gapHalf := by
    -- The second block update cannot increase the objective gap relative to the half-step.
    simpa [gapHalf, gapNext, xHalf] using
      two_block_next_iterate_objective_gap_le_half_step_gap
      (hg1_proper := hproblem.g1_proper) (hg2_proper := hproblem.g2_proper)
        (FOpt := FOpt) htraj hx0 n
  have hgapNext_nonneg : 0 ≤ gapNext := by
    -- The next-iterate objective gap is nonnegative.
    simpa [gapNext] using
      two_block_objective_gap_nonneg_of_problem htraj hxStar hFOpt hx0 (n + 1)
  have hsquare :
      gapNext ^ (2 : ℕ) ≤ gapHalf ^ (2 : ℕ) := by
    -- Monotonicity of the nonnegative gaps upgrades to their squares.
    nlinarith [hmono, hgapNext_nonneg]
  have hc1_nonneg : 0 ≤ c1 := by
    have hL1_pos : 0 < (L1 : ℝ) := L1.2
    have hR_pos : 0 < (R : ℝ) := R.2
    dsimp [c1]
    positivity
  have hc2_nonneg : 0 ≤ c2 := by
    have hL2_pos : 0 < (L2 : ℝ) := L2.2
    have hR_pos : 0 < (R : ℝ) := R.2
    dsimp [c2]
    positivity
  have h1next :
      gapCurrent - gapHalf ≥ c1 * gapNext ^ (2 : ℕ) := by
    -- The first-block quadratic gap also controls the smaller next-iterate square.
    have hscale := mul_le_mul_of_nonneg_left hsquare hc1_nonneg
    linarith [h1, hscale]
  have hhalf_nonneg : 0 ≤ gapCurrent - gapHalf := by
    -- The first-block quadratic estimate already implies the half-step objective decreases.
    have hsq_nonneg : 0 ≤ gapHalf ^ (2 : ℕ) := sq_nonneg gapHalf
    nlinarith [h1, hc1_nonneg, hsq_nonneg]
  have hnext_nonneg : 0 ≤ gapHalf - gapNext := by
    -- The half-step objective dominates the next-iterate objective.
    linarith [hmono]
  by_cases hL : (L1 : ℝ) ≤ (L2 : ℝ)
  · have hmain :
        gapCurrent - gapNext ≥ c1 * gapNext ^ (2 : ℕ) := by
      -- When `L₁ ≤ L₂`, the desired coefficient is the first-block one.
      linarith [h1next, hnext_nonneg]
    simpa [gapCurrent, gapNext, c1, min_eq_left hL]
      using hmain
  · have hL' : (L2 : ℝ) ≤ (L1 : ℝ) := le_of_not_ge hL
    have hmain :
        gapCurrent - gapNext ≥ c2 * gapNext ^ (2 : ℕ) := by
      -- Otherwise the desired coefficient is the second-block one.
      linarith [h2, hhalf_nonneg]
    simpa [gapCurrent, gapNext, c2, min_eq_right hL']
      using hmain

/-- For an exact two-block trajectory starting in the effective domain, a radius
bounding the initial sublevel around a fixed optimizer yields the geometric-or-sublinear
objective-gap estimate. -/
lemma two_block_objective_gap_le_max_geometric_or_sublinear_core
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hxStar : IsMinOn (two_block_alternating_minimization_objective f.toEReal g1 g2) Set.univ xStar)
    (hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal))
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (hR :
      ∀ ⦃y : E1 × E2⦄,
        (two_block_alternating_minimization_objective f.toEReal g1 g2) y ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) →
        ‖y - xStar‖ ≤ (R : ℝ))
    (k : ℕ) (hk : 2 ≤ k) :
    ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 k, x2 k)).toReal - FOpt ≤
      max
        (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) *
          (((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0)).toReal - FOpt))
        ((8 * min (L1 : ℝ) (L2 : ℝ) * ((R : ℝ) ^ (2 : ℕ))) / ((k - 1 : ℕ) : ℝ)) := by
  let γ : PosReal := ⟨2 * min (L1 : ℝ) (L2 : ℝ) * ((R : ℝ) ^ (2 : ℕ)), by
    have hmin_pos : 0 < min (L1 : ℝ) (L2 : ℝ) := by
      exact lt_min (PosReal.coe_pos L1) (PosReal.coe_pos L2)
    have hR_pos : 0 < (R : ℝ) ^ (2 : ℕ) := by
      nlinarith [PosReal.coe_pos R]
    exact mul_pos (mul_pos (by norm_num) hmin_pos) hR_pos⟩
  have hγ :
      4 * (γ : ℝ) ≤ 8 * min (L1 : ℝ) (L2 : ℝ) * ((R : ℝ) ^ (2 : ℕ)) := by
    have hγ_eq :
        4 * (γ : ℝ) = 8 * min (L1 : ℝ) (L2 : ℝ) * ((R : ℝ) ^ (2 : ℕ)) := by
      dsimp [γ]
      ring
    exact hγ_eq.le
  have hgap_nonneg :
      ∀ n : ℕ, 0 ≤ ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal - FOpt := by
    -- Each iterate is finite and lies above the optimal value.
    intro n
    exact two_block_objective_gap_nonneg_of_problem htraj hxStar hFOpt hx0 n
  have hstep :
      ∀ n : ℕ,
        (((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 n, x2 n)).toReal - FOpt) - (((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal - FOpt) ≥
          (1 / (γ : ℝ)) * ((((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 (n + 1), x2 (n + 1))).toReal - FOpt) ^ (2 : ℕ)) := by
    intro n
    simpa [γ] using
      two_block_objective_gap_quadratic_recurrence
        htraj hxStar hFOpt hx0 hR n
  exact
    two_block_objective_gap_le_of_quadratic_recurrence
      γ hγ hgap_nonneg hstep k hk

/-- If the initial pair `x^0 = (x₁^0, x₂^0)` lies in `dom(F)`, then under
an explicit initial-sublevel radius witness `R`, every `k ≥ 2` objective gap is
bounded by the maximum of the geometric term
`(1 / 2)^((k - 1) / 2) (F(x^0) - F_opt)` and the sublinear term
`8 min {L₁, L₂} R^2 / (k - 1)`. -/
theorem
    two_block_objective_gap_le_max_geometric_or_sublinear_of_initial_radius
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2))
    (R : PosReal)
    (hR :
      ∀ ⦃y xStar : E1 × E2⦄,
        (two_block_alternating_minimization_objective f.toEReal g1 g2) y ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) →
        xStar ∈ XStar →
        ‖y - xStar‖ ≤ (R : ℝ))
    (k : ℕ) (hk : 2 ≤ k) :
    ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 k, x2 k)).toReal - FOpt ≤
      max
        (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) *
          (((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0)).toReal - FOpt))
        ((8 * min (L1 : ℝ) (L2 : ℝ) * ((R : ℝ) ^ (2 : ℕ))) / ((k - 1 : ℕ) : ℝ)) := by
  rcases hproblem.optimal_set_nonempty with ⟨xStar, hxStar_mem⟩
  have hxStar : IsMinOn (two_block_alternating_minimization_objective f.toEReal g1 g2) Set.univ xStar := by
    -- Rewrite optimal-set membership through the canonical unconstrained-solution owner.
    simpa [hproblem.optimal_set_eq, mem_unconstrained_problem_solutions_iff] using hxStar_mem
  have hFOpt_lower : (FOpt : EReal) ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar :=
    hproblem.optimal_value_isGLB.1 ⟨xStar, rfl⟩
  have hFOpt_upper : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar ≤ (FOpt : EReal) := by
    -- The chosen optimizer is a lower bound for the whole objective range,
    -- so the glb lies above it.
    refine hproblem.optimal_value_isGLB.2 ?_
    rintro _ ⟨y, rfl⟩
    exact (isMinOn_iff.mp hxStar) y (by simp)
  have hFOpt : (two_block_alternating_minimization_objective f.toEReal g1 g2) xStar = (FOpt : EReal) := le_antisymm hFOpt_upper hFOpt_lower
  have hR' :
      ∀ ⦃y : E1 × E2⦄,
        (two_block_alternating_minimization_objective f.toEReal g1 g2) y ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) →
        ‖y - xStar‖ ≤ (R : ℝ) :=
    fun {_} hy ↦ hR hy hxStar_mem
  -- Reduce to the core theorem after fixing one optimal point and one compatible radius witness.
  exact
    two_block_objective_gap_le_max_geometric_or_sublinear_core
      htraj hxStar hFOpt hx0 hR' k hk

/-- For a convex two-block rate problem, an exact trajectory starting in the effective
domain admits a single radius `R` bounding the initial sublevel about every optimizer. For
each `k ≥ 2`, the objective gap is bounded by the maximum of the initial gap times
`(1 / 2)^((k - 1) / 2)` and `8 * min L1 L2 * R² / (k - 1)`. -/
theorem two_block_objective_gap_le_max_geometric_or_sublinear
    [hproblem : IsTwoBlockAlternatingMinimizationConvexRateProblem f g1 g2 XStar FOpt L1 L2]
    (htraj : is_two_block_alternating_minimization_trajectory f.toEReal g1 g2 x1 x2)
    (hx0 : (x1 0, x2 0) ∈ effective_domain (two_block_alternating_minimization_objective f.toEReal g1 g2)) :
    ∃ R : PosReal,
      (∀ ⦃y xStar : E1 × E2⦄,
        (two_block_alternating_minimization_objective f.toEReal g1 g2) y ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) →
        xStar ∈ XStar →
        ‖y - xStar‖ ≤ (R : ℝ)) ∧
      ∀ k : ℕ,
        2 ≤ k →
          ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 k, x2 k)).toReal - FOpt ≤
            max
              (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) *
                (((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0)).toReal - FOpt))
              ((8 * min (L1 : ℝ) (L2 : ℝ) * ((R : ℝ) ^ (2 : ℕ))) /
                ((k - 1 : ℕ) : ℝ)) := by
  let α : PosReal := ⟨max ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0)).toReal 1, by
    change 0 < max ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0)).toReal 1
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩
  have hx0_top : (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) ≠ ⊤ := (mem_effective_domain.mp hx0).ne
  have hx0_le_α : (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) ≤ ((α : ℝ) : EReal) := by
    calc
      (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) ≤ ((((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0)).toReal : ℝ) : EReal) := EReal.le_coe_toReal hx0_top
      _ ≤ ((α : ℝ) : EReal) := by
            exact_mod_cast (le_max_left ((two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0)).toReal (1 : ℝ))
  rcases
      TwoBlockConvexRate.bounded_initial_sublevel_distance_to_each_optimal_point
        hproblem hx0_le_α with
    ⟨R, hR⟩
  have hR' :
      ∀ ⦃y xStar : E1 × E2⦄,
        (two_block_alternating_minimization_objective f.toEReal g1 g2) y ≤ (two_block_alternating_minimization_objective f.toEReal g1 g2) (x1 0, x2 0) →
        xStar ∈ XStar →
        ‖y - xStar‖ ≤ (R : ℝ) :=
    fun {_ _} hy hxStar ↦ hR hy hxStar
  refine ⟨R, hR', ?_⟩
  intro k hk
  -- Apply the explicit-radius bound with the radius of the initial sublevel.
  exact
    two_block_objective_gap_le_max_geometric_or_sublinear_of_initial_radius
      htraj hx0 R hR' k hk

end
