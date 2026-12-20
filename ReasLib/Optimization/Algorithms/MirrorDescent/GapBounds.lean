/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.MirrorDescent.BregmanForm
public import ReasLib.Optimization.Algorithms.MirrorDescent.Stepsize
public import ReasLib.Optimization.BestValue
import ReasLib.Analysis.Convex.Subdifferential

/-!
# Objective gap bounds for Mirror-C

A Mirror-C step bounds a stepsize-weighted composite objective gap by the
decrease in Bregman distance to an optimizer and a correction involving the
squared subgradient norm. Summing these estimates telescopes the Bregman
distances. For a nonnegative penalty and nonincreasing stepsizes, the shifted
penalty terms give a bound on the running-best objective gap.

A prescribed constant stepsize gives an inverse-square-root bound in the
horizon under the stated penalty assumptions. The predefined diminishing
schedule gives a bound of order `log k / √k`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9.
-/

public section

noncomputable section

universe u

open scoped BigOperators Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f g ω : E → EReal} {XStar : Set E} {FOpt σ : ℝ}
variable {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}

/-- At each Mirror-C iterate for a composite convex minimization problem, the real part of the
composite objective equals the sum of the real parts of its terms. -/
lemma mirrorCObjectiveValue_toReal_eq_add
    (h_problem : IsCompositeConvexMinimizationProblem f g XStar FOpt)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    (n : ℕ) :
    (f (x n) + g (x n)).toReal = (f (x n)).toReal + (g (x n)).toReal := by
  -- The trajectory stays in `dom(g)`, and the standing problem assumptions place `dom(g)` inside
  -- the finite-valued interior of `f`.
  have hxg : x n ∈ effective_domain g := h_traj.mem_effective_domain n
  have hxf : x n ∈ effective_domain f := by
    exact interior_subset (h_problem.g_effective_domain_subset_interior_f_effective_domain hxg)
  have hf_top : f (x n) ≠ ⊤ := (mem_effective_domain.mp hxf).ne
  have hf_bot : f (x n) ≠ ⊥ := h_problem.toIsProperExtendedRealFunction.ne_bot (x n)
  have hg_top : g (x n) ≠ ⊤ := (mem_effective_domain.mp hxg).ne
  have hg_bot : g (x n) ≠ ⊥ := h_problem.g_proper.ne_bot (x n)
  -- `EReal.toReal_add` converts the finite extended-real sum to the displayed real sum.
  rw [EReal.toReal_add hf_top hf_bot hg_top hg_bot]

/-- For any comparison point in the penalty domain, a Mirror-C step bounds the scaled pairing
and penalty difference by the Bregman differences and the scaled step pairing. -/
lemma mirrorCStepPairingPenalty_le
    (h_problem : IsCompositeConvexMinimizationProblem f g XStar FOpt)
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    (n : ℕ) {u : E} (hu : u ∈ effective_domain g) :
    t n * s n (x n - u) + t n * ((g (x (n + 1))).toReal - (g u).toReal) ≤
      B[ω] u (x n) - B[ω] u (x (n + 1)) - B[ω] (x (n + 1)) (x n) +
        t n * s n (x n - x (n + 1)) := by
  -- Apply directional second-prox optimality and rewrite with the three-point identity.
  let ψ : E → EReal := mirrorCLinearPenalty g (s n) (t n)
  have ht_pos : 0 < t n := h_traj.stepsize_pos n
  have hψ_dom : effective_domain ψ = effective_domain g := by
    simpa [ψ] using
      mirrorCLinearPenalty_effectiveDomain_eq (g := g) (sn := s n) ht_pos
  have hψ_data :
      IsProperExtendedRealFunction ψ ∧ is_convex_function ψ := by
    simpa [ψ] using
      mirrorCLinearPenaltyData
        (f := f) (g := g) (XStar := XStar) (FOpt := FOpt)
        h_problem (s n) ht_pos
  have huψ : u ∈ effective_domain ψ := by
    simpa [hψ_dom] using hu
  have hxnextψ : x (n + 1) ∈ effective_domain ψ := by
    simpa [hψ_dom] using h_traj.mem_effective_domain (n + 1)
  have hmin :
      IsMinOn (secondProxObjective ψ ω (x n)) Set.univ (x (n + 1)) := by
    simpa [ψ] using mirrorCStepBregmanForm_isMinOn hω h_traj n
  have hopt_real_base :
      inner ℝ
          ((∇ (fun z ↦ (ω z).toReal) (x n)) - (∇ (fun z ↦ (ω z).toReal) (x (n + 1))))
          (u - x (n + 1)) ≤
        (ψ u).toReal - (ψ (x (n + 1))).toReal := by
    exact secondProxOptimality_real_of_differentiableAt
      (hψ_proper := hψ_data.1) (hψ_convex := hψ_data.2) (hmin := hmin)
      (ha := hxnextψ) (hu := huψ)
      (hω_diff _ (h_traj.mem_subdifferential_domain (n + 1)))
  have hψxnext_toReal :
      (ψ (x (n + 1))).toReal =
        t n * s n (x (n + 1)) + t n * (g (x (n + 1))).toReal := by
    simpa [ψ] using
      mirrorCLinearPenalty_toReal_eq
        (g := g) h_problem.g_proper (s n) ht_pos (h_traj.mem_effective_domain (n + 1))
  have hψu_toReal :
      (ψ u).toReal = t n * s n u + t n * (g u).toReal := by
    simpa [ψ] using
      mirrorCLinearPenalty_toReal_eq
        (g := g) h_problem.g_proper (s n) ht_pos hu
  have hreal :
      inner ℝ
          ((∇ (fun z ↦ (ω z).toReal) (x n)) - (∇ (fun z ↦ (ω z).toReal) (x (n + 1))))
          (u - x (n + 1)) +
        (t n * s n (x (n + 1)) + t n * (g (x (n + 1))).toReal) ≤
      t n * s n u + t n * (g u).toReal := by
    rw [← hψxnext_toReal, ← hψu_toReal]
    linarith [hopt_real_base]
  have hinner :
      inner ℝ
          ((∇ (fun z ↦ (ω z).toReal) (x n)) - (∇ (fun z ↦ (ω z).toReal) (x (n + 1))))
          (u - x (n + 1)) ≤
        t n * s n (u - x (n + 1)) +
          t n * ((g u).toReal - (g (x (n + 1))).toReal) := by
    have hs_apply : s n (u - x (n + 1)) = s n u - s n (x (n + 1)) := by
      rw [map_sub]
    nlinarith [hreal, hs_apply]
  have hthree :
      inner ℝ
          ((∇ (fun z ↦ (ω z).toReal) (x n)) - (∇ (fun z ↦ (ω z).toReal) (x (n + 1))))
          (u - x (n + 1)) +
        B[ω] u (x n) =
      B[ω] u (x (n + 1)) + B[ω] (x (n + 1)) (x n) := by
    exact mirrorCThreePointAddForm
      (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t) h_traj n u
  have hthree_le :
      B[ω] u (x (n + 1)) + B[ω] (x (n + 1)) (x n) - B[ω] u (x n) ≤
        t n * s n (u - x (n + 1)) +
          t n * ((g u).toReal - (g (x (n + 1))).toReal) := by
    nlinarith [hinner, hthree]
  have hs_shift :
      s n (u - x (n + 1)) = s n (x n - x (n + 1)) - s n (x n - u) := by
    repeat rw [map_sub]
    ring
  -- Collect the pairing identity and the second-prox comparison into the textbook one-step form.
  nlinarith [hthree_le, hs_shift]

/-- At an optimal comparison point, the shifted composite objective gap along a Mirror-C
trajectory is bounded by the current subgradient pairing and shifted penalty difference. -/
lemma mirrorCSubgradientShiftedGap_le
    (h_problem : IsCompositeConvexMinimizationProblem f g XStar FOpt)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    {xStar : E} (hxStar : xStar ∈ XStar) (n : ℕ) :
    (f (x n)).toReal + (g (x (n + 1))).toReal - FOpt ≤
      s n (x n - xStar) + ((g (x (n + 1))).toReal - (g xStar).toReal) := by
  have hxStar_g : xStar ∈ effective_domain g :=
    mirrorCOptimalPoint_memEffectiveDomain h_problem hxStar
  have hxStar_f : xStar ∈ effective_domain f := by
    exact interior_subset
      (h_problem.g_effective_domain_subset_interior_f_effective_domain hxStar_g)
  have hxn_f : x n ∈ effective_domain f := by
    exact interior_subset
      (h_problem.g_effective_domain_subset_interior_f_effective_domain
        (h_traj.mem_effective_domain n))
  have hsub_real :
      s n (xStar - x n) ≤ (f xStar).toReal - (f (x n)).toReal := by
    exact subgradient_eval_le_toReal_sub
      f (x n) xStar
      (fun z _ ↦ h_problem.toIsProperExtendedRealFunction.ne_bot z)
      hxn_f hxStar_f (mem_strongDualSubdifferential.mp (h_traj.subgradient_mem n))
  have hreverse : s n (xStar - x n) = -s n (x n - xStar) := by
    rw [show xStar - x n = -(x n - xStar) by abel, map_neg]
  have hpairing :
      (f (x n)).toReal - (f xStar).toReal ≤ s n (x n - xStar) := by
    nlinarith [hsub_real, hreverse]
  have hxStar_top : f xStar ≠ ⊤ := (mem_effective_domain.mp hxStar_f).ne
  have hxStar_bot : f xStar ≠ ⊥ := h_problem.toIsProperExtendedRealFunction.ne_bot xStar
  have hgxStar_top : g xStar ≠ ⊤ := (mem_effective_domain.mp hxStar_g).ne
  have hgxStar_bot : g xStar ≠ ⊥ := h_problem.g_proper.ne_bot xStar
  have hFOpt_split : (f xStar).toReal + (g xStar).toReal = FOpt := by
    rw [← compositeOptimalPoint_toReal_eq_FOpt h_problem hxStar]
    exact (EReal.toReal_add hxStar_top hxStar_bot hgxStar_top hgxStar_bot).symm
  -- Replace `FOpt` by the optimizer value and keep only the subgradient pairing on the right.
  nlinarith [hpairing, hFOpt_split]

/-- Strong convexity of the potential bounds the Mirror-C step pairing minus the step Bregman
distance by the squared stepsize times the squared subgradient norm divided by `2 * σ`. -/
lemma mirrorCStepMixedTerm_le
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    (n : ℕ) :
    t n * s n (x n - x (n + 1)) - B[ω] (x (n + 1)) (x n) ≤
      ((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) / (2 * σ) := by
  -- Bound the linear term by the operator norm, absorb it with Young, and then use the quadratic
  -- Bregman lower bound to cancel the remaining norm square.
  let diff := x n - x (n + 1)
  have hquadratic :
      (σ / 2) * ‖diff‖ ^ (2 : ℕ) ≤ B[ω] (x (n + 1)) (x n) := by
    simpa [diff, norm_sub_rev] using
      bregmanDistance_lower_quadratic_bound_of_strongConvexOn
        hω.strongConvexOn (h_traj.mem_effective_domain (n + 1))
        (h_traj.mem_effective_domain n) (hω_diff _ (h_traj.mem_subdifferential_domain n))
  have happly_norm :
      |s n diff| ≤ ‖s n‖ * ‖diff‖ := by
    simpa [diff, Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (s n) diff
  have happly_le :
      t n * s n diff ≤ t n * (‖s n‖ * ‖diff‖) := by
    have hs_le : s n diff ≤ ‖s n‖ * ‖diff‖ := le_trans (le_abs_self _) happly_norm
    exact mul_le_mul_of_nonneg_left hs_le (le_of_lt (h_traj.stepsize_pos n))
  have hyoung_aux :
      2 * ‖diff‖ * (t n * ‖s n‖) ≤
        σ * ‖diff‖ ^ (2 : ℕ) + σ⁻¹ * (t n * ‖s n‖) ^ (2 : ℕ) := by
    simpa [diff, mul_comm, mul_left_comm, mul_assoc] using
      two_mul_le_add_mul_sq (a := ‖diff‖) (b := t n * ‖s n‖) hω.sigma_pos
  have hyoung :
      t n * (‖s n‖ * ‖diff‖) ≤
        ((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) / (2 * σ) +
          (σ / 2) * ‖diff‖ ^ (2 : ℕ) := by
    have hdouble :
        2 * (t n * (‖s n‖ * ‖diff‖)) ≤
          2 *
            ((((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) / (2 * σ)) +
              (σ / 2) * ‖diff‖ ^ (2 : ℕ)) := by
      calc
        2 * (t n * (‖s n‖ * ‖diff‖)) = 2 * ‖diff‖ * (t n * ‖s n‖) := by
          ring
        _ ≤ σ * ‖diff‖ ^ (2 : ℕ) + σ⁻¹ * (t n * ‖s n‖) ^ (2 : ℕ) := hyoung_aux
        _ =
          2 *
            ((((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) / (2 * σ)) +
              (σ / 2) * ‖diff‖ ^ (2 : ℕ)) := by
            field_simp [pow_two, hω.sigma_pos.ne']
            ring
    nlinarith
  -- The quadratic term from Young is exactly dominated by the Bregman lower bound.
  nlinarith [happly_le, hyoung, hquadratic]

/-- The stepsize-weighted shifted objective gap of a Mirror-C step is bounded by the decrease
in Bregman distance to an optimizer and the squared stepsize and subgradient norm correction. -/
lemma mirrorCStepShiftedObjectiveGap_le
    (h_problem : IsCompositeConvexMinimizationProblem f g XStar FOpt)
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    {xStar : E} (hxStar : xStar ∈ XStar) (n : ℕ) :
    t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt) ≤
      B[ω] xStar (x n) - B[ω] xStar (x (n + 1)) +
        ((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) / (2 * σ) := by
  have hxStar_g : xStar ∈ effective_domain g :=
    mirrorCOptimalPoint_memEffectiveDomain h_problem hxStar
  have hgap :
      (f (x n)).toReal + (g (x (n + 1))).toReal - FOpt ≤
        s n (x n - xStar) + ((g (x (n + 1))).toReal - (g xStar).toReal) :=
    mirrorCSubgradientShiftedGap_le
      (f := f) (g := g) (ω := ω) (XStar := XStar) (FOpt := FOpt)
      (x := x) (s := s) (t := t) h_problem h_traj hxStar n
  have hgap_scaled :
      t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt) ≤
        t n *
          (s n (x n - xStar) + ((g (x (n + 1))).toReal - (g xStar).toReal)) := by
    exact mul_le_mul_of_nonneg_left hgap (le_of_lt (h_traj.stepsize_pos n))
  have hpair :
      t n * s n (x n - xStar) + t n * ((g (x (n + 1))).toReal - (g xStar).toReal) ≤
        B[ω] xStar (x n) - B[ω] xStar (x (n + 1)) - B[ω] (x (n + 1)) (x n) +
          t n * s n (x n - x (n + 1)) :=
    mirrorCStepPairingPenalty_le
      (f := f) (g := g) (ω := ω) (XStar := XStar) (FOpt := FOpt) (σ := σ)
      (x := x) (s := s) (t := t) h_problem hω hω_diff h_traj n hxStar_g
  have hmixed :
      t n * s n (x n - x (n + 1)) - B[ω] (x (n + 1)) (x n) ≤
        ((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) / (2 * σ) :=
    mirrorCStepMixedTerm_le
      (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t) hω hω_diff h_traj n
  -- Assemble the subgradient rewrite, the prox inequality, and the mixed-term estimate.
  nlinarith [hgap_scaled, hpair, hmixed]

/-- The shifted Mirror-C gaps summed through iteration `k` are bounded by the initial Bregman
distance to an optimizer and the sum of the squared stepsize and subgradient norm corrections. -/
lemma mirrorCShiftedGapPrefixSum_le
    (h_problem : IsCompositeConvexMinimizationProblem f g XStar FOpt)
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    Finset.sum (Finset.range (k + 1))
      (fun n ↦ t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt)) ≤
      B[ω] xStar (x 0) +
        (1 / (2 * σ)) *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) := by
  -- Sum the one-step estimate, telescope the Bregman terms, and drop the terminal nonnegative
  -- Bregman distance.
  have hsum_le :
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt)) ≤
        Finset.sum (Finset.range (k + 1))
          (fun n ↦
            (B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) +
              ((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) / (2 * σ)) := by
    exact Finset.sum_le_sum fun n _ ↦
      mirrorCStepShiftedObjectiveGap_le
        (f := f) (g := g) (ω := ω) (XStar := XStar) (FOpt := FOpt) (σ := σ)
        (x := x) (s := s) (t := t) h_problem hω hω_diff h_traj hxStar n
  have htelescope :
      ∀ m : ℕ,
        Finset.sum (Finset.range (m + 1))
          (fun n ↦ B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) =
        B[ω] xStar (x 0) - B[ω] xStar (x (m + 1)) := by
    intro m
    induction m with
    | zero =>
        simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have hquadraticSum :
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ ((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) / (2 * σ)) =
        (1 / (2 * σ)) *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) := by
    calc
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ ((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) / (2 * σ)) =
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ ((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) * (1 / (2 * σ))) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            ring
      _ =
        (Finset.sum (Finset.range (k + 1)) fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) *
          (1 / (2 * σ)) := by
            rw [Finset.sum_mul]
      _ =
        (1 / (2 * σ)) *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) := by
            ring
  have hxStar_dom : xStar ∈ effective_domain g :=
    mirrorCOptimalPoint_memEffectiveDomain h_problem hxStar
  have hterminal_nonneg : 0 ≤ B[ω] xStar (x (k + 1)) := by
    have hquadratic_nonneg : 0 ≤ (σ / 2) * ‖xStar - x (k + 1)‖ ^ 2 :=
      mul_nonneg (div_nonneg hω.sigma_pos.le (by norm_num)) (sq_nonneg _)
    refine hquadratic_nonneg.trans ?_
    exact bregmanDistance_lower_quadratic_bound_of_strongConvexOn
      hω.strongConvexOn hxStar_dom (h_traj.mem_effective_domain (k + 1))
      (hω_diff _ (h_traj.mem_subdifferential_domain (k + 1)))
  calc
    Finset.sum (Finset.range (k + 1))
        (fun n ↦ t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt)) ≤
      Finset.sum (Finset.range (k + 1))
        (fun n ↦
          (B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) +
            ((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) / (2 * σ)) := hsum_le
    _ =
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ B[ω] xStar (x n) - B[ω] xStar (x (n + 1))) +
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ ((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) / (2 * σ)) := by
            rw [Finset.sum_add_distrib]
    _ =
      (B[ω] xStar (x 0) - B[ω] xStar (x (k + 1))) +
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ ((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) / (2 * σ)) := by
            rw [htelescope k]
    _ ≤
      B[ω] xStar (x 0) +
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ ((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) / (2 * σ)) := by
            nlinarith
    _ =
      B[ω] xStar (x 0) +
        (1 / (2 * σ)) *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) := by
            rw [hquadraticSum]

/-- With nonnegative penalty values and antitone stepsizes, the weighted penalty prefix is
bounded by the initial weighted penalty plus the prefix with shifted iterates. -/
lemma mirrorCPenaltyPrefix_le_shiftedPenaltyPrefix
    (h_nonneg : ∀ z ∈ effective_domain g, 0 ≤ g z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    (h_stepsize_antitone : Antitone t)
    (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * (g (x n)).toReal) ≤
      (t 0) * (g (x 0)).toReal +
        Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * (g (x (n + 1))).toReal) := by
  -- Rewrite the prefix sum by isolating the initial term, then compare the remaining weights
  -- pointwise using antitonicity of `t` and add the final nonnegative shifted term.
  have hg_nonneg : ∀ n : ℕ, 0 ≤ (g (x n)).toReal := by
    intro n
    exact EReal.toReal_nonneg (h_nonneg (x n) (h_traj.mem_effective_domain n))
  have hcore :
      Finset.sum (Finset.range k) (fun n ↦ t (n + 1) * (g (x (n + 1))).toReal) ≤
        Finset.sum (Finset.range k) (fun n ↦ t n * (g (x (n + 1))).toReal) := by
    exact Finset.sum_le_sum fun n _ ↦
      mul_le_mul_of_nonneg_right (h_stepsize_antitone (Nat.le_succ n)) (hg_nonneg (n + 1))
  have htail_nonneg : 0 ≤ t k * (g (x (k + 1))).toReal := by
    exact mul_nonneg (le_of_lt (h_traj.stepsize_pos k)) (hg_nonneg (k + 1))
  have htail_le :
      Finset.sum (Finset.range k) (fun n ↦ t n * (g (x (n + 1))).toReal) ≤
        Finset.sum (Finset.range k) (fun n ↦ t n * (g (x (n + 1))).toReal) +
          t k * (g (x (k + 1))).toReal := by
    exact le_add_of_nonneg_right htail_nonneg
  calc
    Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * (g (x n)).toReal) =
      (t 0) * (g (x 0)).toReal +
        Finset.sum (Finset.range k) (fun n ↦ t (n + 1) * (g (x (n + 1))).toReal) := by
          rw [Finset.sum_range_succ']
          ring
    _ ≤
      (t 0) * (g (x 0)).toReal +
        Finset.sum (Finset.range k) (fun n ↦ t n * (g (x (n + 1))).toReal) := by
          simpa [add_assoc, add_left_comm, add_comm] using
            add_le_add_left hcore ((t 0) * (g (x 0)).toReal)
    _ ≤
      (t 0) * (g (x 0)).toReal +
        (Finset.sum (Finset.range k) (fun n ↦ t n * (g (x (n + 1))).toReal) +
          t k * (g (x (k + 1))).toReal) := by
            simpa [add_assoc, add_left_comm, add_comm] using
              add_le_add_left
                htail_le
                ((t 0) * (g (x 0)).toReal)
    _ =
      (t 0) * (g (x 0)).toReal +
        Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * (g (x (n + 1))).toReal) := by
          rw [Finset.sum_range_succ]

/-- For a composite convex problem with nonnegative penalty and antitone Mirror-C stepsizes,
the weighted objective-gap prefix is at most the initial weighted penalty plus the shifted gap prefix. -/
lemma shiftedMirrorCGapSumDominatesObjectiveGap
    (h_problem : IsCompositeConvexMinimizationProblem f g XStar FOpt)
    (h_nonneg : ∀ z ∈ effective_domain g, 0 ≤ g z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    (h_stepsize_antitone : Antitone t)
    (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) ≤
      (t 0) * (g (x 0)).toReal +
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt)) := by
  -- Split both weighted sums into the same base `f`-part plus a penalty prefix comparison.
  let baseSum :=
    Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * ((f (x n)).toReal - FOpt))
  let penaltySum :=
    Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * (g (x n)).toReal)
  let shiftedPenaltySum :=
    Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * (g (x (n + 1))).toReal)
  have hleft :
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) =
        baseSum + penaltySum := by
    -- Rewrite each composite objective into its `f`- and `g`-parts.
    dsimp [baseSum, penaltySum]
    calc
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) =
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ t n * ((f (x n)).toReal - FOpt) + t n * (g (x n)).toReal) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            rw [mirrorCObjectiveValue_toReal_eq_add h_problem h_traj n]
            ring
      _ = baseSum + penaltySum := by
            rw [Finset.sum_add_distrib]
  have hright :
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt)) =
        baseSum + shiftedPenaltySum := by
    -- The shifted sum has the same base term, with only the penalty index translated by one step.
    dsimp [baseSum, shiftedPenaltySum]
    calc
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt)) =
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ t n * ((f (x n)).toReal - FOpt) + t n * (g (x (n + 1))).toReal) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            ring
      _ = baseSum + shiftedPenaltySum := by
            rw [Finset.sum_add_distrib]
  have hpenalty :=
    mirrorCPenaltyPrefix_le_shiftedPenaltyPrefix
      (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t)
      h_nonneg h_traj h_stepsize_antitone k
  rw [hleft, hright]
  nlinarith

/-- For a composite convex problem with nonnegative penalty and antitone Mirror-C stepsizes,
the weighted objective gaps summed through iteration `k` are bounded by the initial weighted
penalty, the initial Bregman distance to any optimizer, and the sum of squared stepsizes times
squared selected subgradient norms divided by twice the strong convexity modulus. -/
theorem mirror_c_weighted_objective_gap_sum_le
    (h_problem : IsCompositeConvexMinimizationProblem f g XStar FOpt)
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_nonneg : ∀ z ∈ effective_domain g, 0 ≤ g z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    (h_stepsize_antitone : Antitone t)
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    Finset.sum (Finset.range (k + 1))
      (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) ≤
      (t 0) * (g (x 0)).toReal +
        B[ω] xStar (x 0) +
        (1 / (2 * σ)) *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) := by
  -- First compare the unshifted weighted objective sum with the shifted one, then apply the
  -- shifted prefix estimate.
  have hshifted :
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) ≤
        (t 0) * (g (x 0)).toReal +
          Finset.sum (Finset.range (k + 1))
            (fun n ↦ t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt)) := by
    exact shiftedMirrorCGapSumDominatesObjectiveGap
      (f := f) (g := g) (ω := ω) (XStar := XStar) (FOpt := FOpt)
      (x := x) (s := s) (t := t) h_problem h_nonneg h_traj h_stepsize_antitone k
  have hprefix :
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt)) ≤
        B[ω] xStar (x 0) +
          (1 / (2 * σ)) *
            Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) := by
    exact mirrorCShiftedGapPrefixSum_le
      (f := f) (g := g) (ω := ω) (XStar := XStar) (FOpt := FOpt) (σ := σ)
      (x := x) (s := s) (t := t) h_problem hω hω_diff h_traj hxStar k
  calc
    Finset.sum (Finset.range (k + 1))
        (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) ≤
      (t 0) * (g (x 0)).toReal +
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt)) := hshifted
    _ ≤
      (t 0) * (g (x 0)).toReal +
        (B[ω] xStar (x 0) +
          (1 / (2 * σ)) *
            Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ))) := by
            simpa [add_assoc, add_left_comm, add_comm] using
              add_le_add_left hprefix ((t 0) * (g (x 0)).toReal)
    _ =
      (t 0) * (g (x 0)).toReal +
        B[ω] xStar (x 0) +
        (1 / (2 * σ)) *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) := by
            ring

/-- For a composite convex problem with nonnegative penalty and antitone Mirror-C stepsizes,
the running-best objective gap through iteration `k` is bounded by the initial weighted penalty,
the initial Bregman distance to any optimizer, and the sum of squared stepsizes times squared
selected subgradient norms divided by twice the strong convexity modulus, all divided by the
prefix sum of the stepsizes. -/
theorem mirror_c_best_value_gap_le
    (h_problem : IsCompositeConvexMinimizationProblem f g XStar FOpt)
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_nonneg : ∀ z ∈ effective_domain g, 0 ≤ g z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    (h_stepsize_antitone : Antitone t)
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    best_achieved_function_value (fun y ↦ (f y + g y).toReal) x k - FOpt ≤
      ((t 0) * (g (x 0)).toReal +
        B[ω] xStar (x 0) +
        (1 / (2 * σ)) *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ))) /
        Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) := by
  let bestGap := best_achieved_function_value (fun y ↦ (f y + g y).toReal) x k - FOpt
  let prefixSum := Finset.sum (Finset.range (k + 1)) (fun n ↦ t n)
  let numerator :=
    (t 0) * (g (x 0)).toReal +
      B[ω] xStar (x 0) +
      (1 / (2 * σ)) *
        Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ))
  -- The initial positive stepsize already appears in every prefix sum.
  have h0_mem : 0 ∈ Finset.range (k + 1) := by
    simp
  have hprefix_ge : t 0 ≤ prefixSum := by
    dsimp [prefixSum]
    simpa using
      (Finset.single_le_sum (fun n _ ↦ le_of_lt (h_traj.stepsize_pos n)) h0_mem)
  have hprefix_pos : 0 < prefixSum := by
    exact lt_of_lt_of_le (h_traj.stepsize_pos 0) hprefix_ge
  have hpointwise :
      ∀ n ∈ Finset.range (k + 1),
        t n * bestGap ≤ t n * ((f (x n) + g (x n)).toReal - FOpt) := by
    intro n hn
    have hbest_le :
        best_achieved_function_value (fun y ↦ (f y + g y).toReal) x k ≤
          (f (x n) + g (x n)).toReal := by
      exact best_achieved_function_value_le_objective_value
        (fun y ↦ (f y + g y).toReal) x k n hn
    have hgap_le : bestGap ≤ (f (x n) + g (x n)).toReal - FOpt := by
      dsimp [bestGap]
      linarith
    exact mul_le_mul_of_nonneg_left hgap_le (le_of_lt (h_traj.stepsize_pos n))
  have hsum_best :
      Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * bestGap) ≤
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) := by
    exact Finset.sum_le_sum hpointwise
  have hsum_best_eq :
      Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * bestGap) = prefixSum * bestGap := by
    dsimp [prefixSum]
    rw [Finset.sum_mul]
  have hweighted :
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) ≤
        numerator := by
    exact mirror_c_weighted_objective_gap_sum_le
      (f := f) (g := g) (ω := ω) (XStar := XStar) (FOpt := FOpt) (σ := σ)
      (x := x) (s := s) (t := t) h_problem hω hω_diff h_nonneg h_traj
      h_stepsize_antitone hxStar k
  have hscaled : prefixSum * bestGap ≤ numerator := by
    calc
      prefixSum * bestGap =
        Finset.sum (Finset.range (k + 1)) (fun n ↦ t n * bestGap) := by
          symm
          exact hsum_best_eq
      _ ≤
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) := hsum_best
      _ ≤ numerator := hweighted
  have hscaled' : bestGap * prefixSum ≤ numerator := by
    simpa [mul_comm] using hscaled
  have hscaled'' :
      (best_achieved_function_value (fun y ↦ (f y + g y).toReal) x k - FOpt) *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) ≤
        ((t 0) * (g (x 0)).toReal +
          B[ω] xStar (x 0) +
          (1 / (2 * σ)) *
            Finset.sum (Finset.range (k + 1)) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ))) := by
    simpa [bestGap, prefixSum, numerator, mul_comm, mul_left_comm, mul_assoc] using hscaled'
  exact (le_div_iff₀ hprefix_pos).2 hscaled''

variable {Lf : ℝ}

/-- For a positive horizon with the prescribed constant Mirror-C stepsize, the sum of squared
steps weighted by squared subgradient norms and scaled by `1 / (2 * σ)` is at most the
upper bound `Theta0` on the initial Bregman distance to an optimizer. -/
lemma mirrorCPrefixCorrection_le_theta
    (h_problem : IsCompositeMirrorDescentProblem f g XStar FOpt Lf)
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    (Theta0 : ℝ)
    {xStar : E} (hxStar : xStar ∈ XStar)
    {N : ℕ} (hN : 0 < N)
    (h_bregman_upper : B[ω] xStar (x 0) ≤ Theta0)
    (h_stepsize :
      ∀ n : Fin N, t n = Real.sqrt (2 * Theta0 * σ) / (Lf * Real.sqrt (N : ℝ))) :
    (1 / (2 * σ)) *
        Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) ≤
      Theta0 := by
  -- First recover `Theta0 ≥ 0` from the nonnegativity of the Bregman term.
  have hx0_dom : x 0 ∈ effective_domain g := h_traj.mem_effective_domain 0
  have hxStar_dom : xStar ∈ effective_domain g :=
    mirrorCOptimalPoint_memEffectiveDomain
      h_problem.toIsCompositeConvexMinimizationProblem hxStar
  have hB_nonneg : 0 ≤ B[ω] xStar (x 0) := by
    have hquadratic_nonneg : 0 ≤ (σ / 2) * ‖xStar - x 0‖ ^ 2 :=
      mul_nonneg (div_nonneg hω.sigma_pos.le (by norm_num)) (sq_nonneg _)
    refine hquadratic_nonneg.trans ?_
    exact bregmanDistance_lower_quadratic_bound_of_strongConvexOn
      hω.strongConvexOn hxStar_dom hx0_dom
      (hω_diff _ (h_traj.mem_subdifferential_domain 0))
  have hTheta0_nonneg : 0 ≤ Theta0 := le_trans hB_nonneg h_bregman_upper
  -- Next bound each selected subgradient norm by `Lf`.
  have hsum_le :
      Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) ≤
        Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * Lf ^ (2 : ℕ)) := by
    refine Finset.sum_le_sum ?_
    intro n hn
    have hs_norm : ‖s n‖ ≤ Lf :=
      h_problem.subgradient_norm_le (h_traj.mem_effective_domain n) (h_traj.subgradient_mem n)
    have hs_sq : ‖s n‖ ^ (2 : ℕ) ≤ Lf ^ (2 : ℕ) := by
      nlinarith [hs_norm, norm_nonneg (s n), h_problem.Lf_pos]
    exact mul_le_mul_of_nonneg_left hs_sq (sq_nonneg (t n))
  have hσ_nonneg : 0 ≤ 1 / (2 * σ) := by
    have htwoσ_pos : 0 < 2 * σ := by
      nlinarith [hω.sigma_pos]
    exact le_of_lt (one_div_pos.mpr htwoσ_pos)
  have hscaled_le :
      (1 / (2 * σ)) *
          Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) ≤
        (1 / (2 * σ)) *
          Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * Lf ^ (2 : ℕ)) := by
    exact mul_le_mul_of_nonneg_left hsum_le hσ_nonneg
  have hterm :
      ∀ n : Fin N,
        (t n) ^ (2 : ℕ) * Lf ^ (2 : ℕ) = (2 * Theta0 * σ) / (N : ℝ) := by
    intro n
    rw [h_stepsize n]
    have hN_real_ne : (N : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hN)
    have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 := by
      positivity
    have hsqrt_arg_nonneg : 0 ≤ 2 * Theta0 * σ := by
      nlinarith [hTheta0_nonneg, hω.sigma_pos]
    let a : ℝ := Real.sqrt (2 * Theta0 * σ)
    let r : ℝ := Real.sqrt (N : ℝ)
    have ha_sq : a * a = 2 * Theta0 * σ := by
      dsimp [a]
      exact Real.mul_self_sqrt hsqrt_arg_nonneg
    have hr_sq : r * r = (N : ℝ) := by
      dsimp [r]
      exact Real.mul_self_sqrt (by positivity : 0 ≤ (N : ℝ))
    calc
      (Real.sqrt (2 * Theta0 * σ) / (Lf * Real.sqrt (N : ℝ))) ^ (2 : ℕ) * Lf ^ (2 : ℕ)
          = a * a / (r * r) := by
              dsimp [a, r]
              rw [pow_two, pow_two]
              field_simp [pow_two, h_problem.Lf_pos.ne', hsqrtN_ne]
      _ = a * a / (N : ℝ) := by rw [hr_sq]
      _ = (2 * Theta0 * σ) / (N : ℝ) := by rw [ha_sq]
  have hscaled_eq :
      (1 / (2 * σ)) *
          Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * Lf ^ (2 : ℕ)) =
        Theta0 := by
    have hsum_eq :
        Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * Lf ^ (2 : ℕ)) =
          Finset.sum Finset.univ (fun _ : Fin N ↦ (2 * Theta0 * σ) / (N : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      exact hterm n
    rw [hsum_eq]
    have hN_real_ne : (N : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hN)
    simp [Finset.sum_const]
    field_simp [hN_real_ne, hω.sigma_pos.ne']
  calc
    (1 / (2 * σ)) *
        Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ))
      ≤ (1 / (2 * σ)) *
          Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * Lf ^ (2 : ℕ)) := hscaled_le
    _ = Theta0 := hscaled_eq

omit [CompleteSpace E] in
/-- For a Mirror-C trajectory with steps constant on `range N` and a penalty nonnegative
on its effective domain, the weighted penalty differences telescope to the initial weighted
penalty minus a nonnegative terminal contribution. -/
lemma mirrorCPrefixShiftedPenaltyLeInitialPenalty
    (h_nonneg : ∀ z ∈ effective_domain g, 0 ≤ g z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    {N : ℕ}
    (h_constRange : ∀ n ∈ Finset.range N, t n = t 0) :
    Finset.sum (Finset.range N)
        (fun n ↦ t n * ((g (x n)).toReal - (g (x (n + 1))).toReal)) ≤
      (t 0) * (g (x 0)).toReal := by
  -- Rewrite every prefix stepsize to the initial constant and telescope the scalar difference sum.
  have htelescopeAux :
      ∀ M : ℕ,
        Finset.sum (Finset.range M)
            (fun n ↦ (g (x n)).toReal - (g (x (n + 1))).toReal) =
          (g (x 0)).toReal - (g (x M)).toReal := by
    intro M
    induction M with
    | zero =>
        simp
    | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have htelescope :
      Finset.sum (Finset.range N)
          (fun n ↦ (g (x n)).toReal - (g (x (n + 1))).toReal) =
        (g (x 0)).toReal - (g (x N)).toReal := htelescopeAux N
  have hterminal_nonneg : 0 ≤ (g (x N)).toReal := by
    exact EReal.toReal_nonneg (h_nonneg (x N) (h_traj.mem_effective_domain N))
  have ht0_nonneg : 0 ≤ t 0 := le_of_lt (h_traj.stepsize_pos 0)
  calc
    Finset.sum (Finset.range N)
        (fun n ↦ t n * ((g (x n)).toReal - (g (x (n + 1))).toReal)) =
      Finset.sum (Finset.range N)
        (fun n ↦ (t 0) * ((g (x n)).toReal - (g (x (n + 1))).toReal)) := by
          refine Finset.sum_congr rfl ?_
          intro n hn
          rw [h_constRange n hn]
    _ =
      (t 0) *
        Finset.sum (Finset.range N)
          (fun n ↦ (g (x n)).toReal - (g (x (n + 1))).toReal) := by
            rw [← Finset.mul_sum]
    _ = (t 0) * ((g (x 0)).toReal - (g (x N)).toReal) := by rw [htelescope]
    _ ≤ (t 0) * (g (x 0)).toReal := by
          nlinarith

/-- For a positive horizon with steps constant on `range N` and a nonnegative penalty on its
effective domain, the sum of weighted Mirror-C objective gaps is bounded by the initial weighted
penalty, the initial Bregman distance to an optimizer, and the quadratic subgradient correction. -/
theorem mirror_c_weighted_objective_gap_sum_le_constant_range_prefix
    (h_problem : IsCompositeMirrorDescentProblem f g XStar FOpt Lf)
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_nonneg : ∀ z ∈ effective_domain g, 0 ≤ g z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    {xStar : E} (hxStar : xStar ∈ XStar)
    {N : ℕ} (hN : 0 < N)
    (h_constRange : ∀ n ∈ Finset.range N, t n = t 0) :
    Finset.sum (Finset.range N)
        (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) ≤
      (t 0) * (g (x 0)).toReal +
        B[ω] xStar (x 0) +
        (1 / (2 * σ)) *
          Finset.sum (Finset.range N) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) := by
  let baseSum :=
    Finset.sum (Finset.range N) (fun n ↦ t n * ((f (x n)).toReal - FOpt))
  let penaltySum :=
    Finset.sum (Finset.range N) (fun n ↦ t n * (g (x n)).toReal)
  let shiftedPenaltySum :=
    Finset.sum (Finset.range N) (fun n ↦ t n * (g (x (n + 1))).toReal)
  have hleft :
      Finset.sum (Finset.range N)
          (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) =
        baseSum + penaltySum := by
    -- Split each finite composite objective value into its `f`- and `g`-parts.
    dsimp [baseSum, penaltySum]
    calc
      Finset.sum (Finset.range N)
          (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) =
        Finset.sum (Finset.range N)
          (fun n ↦ t n * ((f (x n)).toReal - FOpt) + t n * (g (x n)).toReal) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            rw [mirrorCObjectiveValue_toReal_eq_add
              h_problem.toIsCompositeConvexMinimizationProblem h_traj n]
            ring
      _ = baseSum + penaltySum := by
            rw [Finset.sum_add_distrib]
  have hright :
      Finset.sum (Finset.range N)
          (fun n ↦ t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt)) =
        baseSum + shiftedPenaltySum := by
    -- The shifted prefix has the same base term and only moves the penalty index by one step.
    dsimp [baseSum, shiftedPenaltySum]
    calc
      Finset.sum (Finset.range N)
          (fun n ↦ t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt)) =
        Finset.sum (Finset.range N)
          (fun n ↦ t n * ((f (x n)).toReal - FOpt) + t n * (g (x (n + 1))).toReal) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            ring
      _ = baseSum + shiftedPenaltySum := by
            rw [Finset.sum_add_distrib]
  have hpenalty_core :
      Finset.sum (Finset.range N)
          (fun n ↦ t n * ((g (x n)).toReal - (g (x (n + 1))).toReal)) ≤
        (t 0) * (g (x 0)).toReal := by
    exact mirrorCPrefixShiftedPenaltyLeInitialPenalty
      (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t)
      h_nonneg h_traj h_constRange
  have hpenalty :
      penaltySum ≤ (t 0) * (g (x 0)).toReal + shiftedPenaltySum := by
    have hdiff :
        Finset.sum (Finset.range N)
            (fun n ↦ t n * ((g (x n)).toReal - (g (x (n + 1))).toReal)) =
          penaltySum - shiftedPenaltySum := by
      -- Expand the weighted penalty difference into the difference of the two prefix sums.
      dsimp [penaltySum, shiftedPenaltySum]
      calc
        Finset.sum (Finset.range N)
            (fun n ↦ t n * ((g (x n)).toReal - (g (x (n + 1))).toReal)) =
          Finset.sum (Finset.range N)
            (fun n ↦ t n * (g (x n)).toReal - t n * (g (x (n + 1))).toReal) := by
              refine Finset.sum_congr rfl ?_
              intro n hn
              ring
        _ = penaltySum - shiftedPenaltySum := by
              rw [Finset.sum_sub_distrib]
    rw [hdiff] at hpenalty_core
    nlinarith
  have hshifted :
      Finset.sum (Finset.range N)
          (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) ≤
        (t 0) * (g (x 0)).toReal +
          Finset.sum (Finset.range N)
            (fun n ↦ t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt)) := by
    -- Compare the unshifted and shifted objective sums through the penalty telescope above.
    rw [hleft, hright]
    nlinarith
  have hpred : (N - 1) + 1 = N := by
    simpa [Nat.succ_eq_add_one] using Nat.succ_pred_eq_of_pos hN
  have hprefix :
      Finset.sum (Finset.range N)
          (fun n ↦ t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt)) ≤
        B[ω] xStar (x 0) +
          (1 / (2 * σ)) *
            Finset.sum (Finset.range N) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) := by
    simpa only [hpred] using
      mirrorCShiftedGapPrefixSum_le
        h_problem.toIsCompositeConvexMinimizationProblem hω hω_diff h_traj hxStar (N - 1)
  calc
    Finset.sum (Finset.range N)
        (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) ≤
      (t 0) * (g (x 0)).toReal +
        Finset.sum (Finset.range N)
          (fun n ↦ t n * ((f (x n)).toReal + (g (x (n + 1))).toReal - FOpt)) := hshifted
    _ ≤
      (t 0) * (g (x 0)).toReal +
        (B[ω] xStar (x 0) +
          (1 / (2 * σ)) *
            Finset.sum (Finset.range N) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ))) := by
            simpa [add_assoc, add_left_comm, add_comm] using
              add_le_add_left hprefix ((t 0) * (g (x 0)).toReal)
    _ =
      (t 0) * (g (x 0)).toReal +
        B[ω] xStar (x 0) +
        (1 / (2 * σ)) *
          Finset.sum (Finset.range N) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) := by
            ring

/-- On a nonempty `Fin N` prefix with constant steps and a nonnegative penalty on its effective
domain, the sum of weighted Mirror-C objective gaps is bounded by the initial weighted penalty,
the initial Bregman distance to an optimizer, and the quadratic subgradient correction. -/
theorem mirror_c_weighted_objective_gap_sum_le_constant_prefix
    (h_problem : IsCompositeMirrorDescentProblem f g XStar FOpt Lf)
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_nonneg : ∀ z ∈ effective_domain g, 0 ≤ g z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    {xStar : E} (hxStar : xStar ∈ XStar)
    {N : ℕ} (hN : 0 < N)
    (h_const : ∀ n : Fin N, t n = t 0) :
    Finset.sum Finset.univ
        (fun n : Fin N ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) ≤
      (t 0) * (g (x 0)).toReal +
        B[ω] xStar (x 0) +
        (1 / (2 * σ)) *
          Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) := by
  have h_constRange : ∀ n ∈ Finset.range N, t n = t 0 := by
    -- Transport the `Fin N` constancy hypothesis to the matching `Finset.range N` statement once.
    intro n hn
    exact h_const ⟨n, by simpa using hn⟩
  have hobjective_sum :
      Finset.sum Finset.univ (fun n : Fin N ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) =
        Finset.sum (Finset.range N) (fun n ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) := by
    simpa using
      (Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) N)
  have hcorrection_sum :
      Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) =
        Finset.sum (Finset.range N) (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) := by
    simpa using
      (Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) N)
  -- Transport the range estimate to the sums indexed by `Fin N`.
  rw [hobjective_sum, hcorrection_sum]
  exact
    mirror_c_weighted_objective_gap_sum_le_constant_range_prefix
      (f := f) (g := g) (ω := ω) (XStar := XStar) (FOpt := FOpt) (Lf := Lf) (σ := σ)
      (x := x) (s := s) (t := t)
      h_problem hω hω_diff h_nonneg h_traj hxStar hN h_constRange

/-- For Mirror-C with constant positive steps on a nonempty prefix and a nonnegative penalty on
its effective domain, the running-best objective gap is bounded by the sum of the initial weighted
penalty, initial Bregman distance, and quadratic correction, divided by the sum of the steps. -/
theorem mirror_c_best_value_gap_le_constant_prefix
    (h_problem : IsCompositeMirrorDescentProblem f g XStar FOpt Lf)
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_nonneg : ∀ z ∈ effective_domain g, 0 ≤ g z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    {xStar : E} (hxStar : xStar ∈ XStar)
    {N : ℕ} (hN : 0 < N)
    (h_const : ∀ n : Fin N, t n = t 0) :
    best_achieved_function_value (fun y ↦ (f y + g y).toReal) x (N - 1) - FOpt ≤
      ((t 0) * (g (x 0)).toReal +
        B[ω] xStar (x 0) +
        (1 / (2 * σ)) *
          Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ))) /
        Finset.sum Finset.univ (fun n : Fin N ↦ t n) := by
  let bestGap := best_achieved_function_value (fun y ↦ (f y + g y).toReal) x (N - 1) - FOpt
  let prefixSum := Finset.sum Finset.univ (fun n : Fin N ↦ t n)
  let numerator :=
    (t 0) * (g (x 0)).toReal +
      B[ω] xStar (x 0) +
      (1 / (2 * σ)) *
        Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ))
  let n0 : Fin N := ⟨0, hN⟩
  have hprefix_ge_n0 : t n0 ≤ prefixSum := by
    -- The positive initial stepsize already appears in the finite prefix sum.
    dsimp [prefixSum]
    exact
      Finset.single_le_sum
        (f := fun n : Fin N ↦ t n) (s := Finset.univ) (a := n0)
        (fun n _ ↦ le_of_lt (h_traj.stepsize_pos n))
        (by simp : n0 ∈ Finset.univ)
  have hprefix_ge : t 0 ≤ prefixSum := by
    simpa [n0] using hprefix_ge_n0
  have hprefix_pos : 0 < prefixSum := by
    exact lt_of_lt_of_le (h_traj.stepsize_pos 0) hprefix_ge
  have hpred : (N - 1) + 1 = N := by
    simpa [Nat.succ_eq_add_one] using Nat.succ_pred_eq_of_pos hN
  have hpointwise :
      ∀ n : Fin N, n ∈ Finset.univ →
        t n * bestGap ≤ t n * ((f (x n) + g (x n)).toReal - FOpt) := by
    intro n hn
    have hbest_le :
        best_achieved_function_value (fun y ↦ (f y + g y).toReal) x (N - 1) ≤
          (f (x n) + g (x n)).toReal := by
      exact best_achieved_function_value_le_objective_value
        (fun y ↦ (f y + g y).toReal) x (N - 1) n
        (by
          simp [hpred])
    have hgap_le : bestGap ≤ (f (x n) + g (x n)).toReal - FOpt := by
      dsimp [bestGap]
      linarith
    exact mul_le_mul_of_nonneg_left hgap_le (le_of_lt (h_traj.stepsize_pos n))
  have hsum_best :
      Finset.sum Finset.univ (fun n : Fin N ↦ t n * bestGap) ≤
        Finset.sum Finset.univ (fun n : Fin N ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) := by
    -- Sum the pointwise running-best comparison over the whole prefix.
    exact Finset.sum_le_sum hpointwise
  have hsum_best_eq :
      Finset.sum Finset.univ (fun n : Fin N ↦ t n * bestGap) = prefixSum * bestGap := by
    dsimp [prefixSum]
    rw [Finset.sum_mul]
  have hweighted :
      Finset.sum Finset.univ
          (fun n : Fin N ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) ≤
        numerator := by
    dsimp [numerator]
    exact mirror_c_weighted_objective_gap_sum_le_constant_prefix
      (f := f) (g := g) (ω := ω) (XStar := XStar) (FOpt := FOpt) (Lf := Lf) (σ := σ)
      (x := x) (s := s) (t := t) h_problem hω hω_diff h_nonneg h_traj hxStar hN h_const
  have hscaled : prefixSum * bestGap ≤ numerator := by
    -- Combine the summed pointwise bounds with the finite-prefix weighted-gap estimate.
    calc
      prefixSum * bestGap =
        Finset.sum Finset.univ (fun n : Fin N ↦ t n * bestGap) := by
          symm
          exact hsum_best_eq
      _ ≤
        Finset.sum Finset.univ
          (fun n : Fin N ↦ t n * ((f (x n) + g (x n)).toReal - FOpt)) := hsum_best
      _ ≤ numerator := hweighted
  change
    best_achieved_function_value (fun y ↦ (f y + g y).toReal) x (N - 1) - FOpt ≤
      numerator / prefixSum
  have hscaled' : bestGap * prefixSum ≤ numerator := by
    simpa [mul_comm] using hscaled
  exact
    (le_div_iff₀ hprefix_pos).2
      (by
        simpa [bestGap, prefixSum, numerator] using hscaled')

/-- Suppose the Mirror-C penalty is nonnegative on its effective domain and vanishes at the
initial iterate. If the initial Bregman distance to an optimizer is at most `Theta0` and the
first `N > 0` steps all equal `√(2 * Theta0 * σ) / (Lf * √N)`, the best objective gap over
those iterates is at most `Lf * √(2 * Theta0) / (√σ * √N)`. -/
theorem mirror_c_best_value_gap_le_one_div_sqrt_of_constant_stepsizes
    (h_problem : IsCompositeMirrorDescentProblem f g XStar FOpt Lf)
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_nonneg : ∀ z ∈ effective_domain g, 0 ≤ g z)
    (h_g0 : g (x 0) = 0)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    (Theta0 : ℝ)
    {xStar : E} (hxStar : xStar ∈ XStar)
    {N : ℕ} (hN : 0 < N)
    (h_bregman_upper : B[ω] xStar (x 0) ≤ Theta0)
    (h_stepsize :
      ∀ n : Fin N, t n = Real.sqrt (2 * Theta0 * σ) / (Lf * Real.sqrt (N : ℝ))) :
    best_achieved_function_value (fun y : E ↦ (f y + g y).toReal) x (N - 1) - FOpt ≤
      Lf * Real.sqrt (2 * Theta0) / (Real.sqrt σ * Real.sqrt (N : ℝ)) := by
  let β : ℝ := Lf ^ 2 / (2 * σ)
  let prefixSum := Finset.sum Finset.univ (fun n : Fin N ↦ t n)
  let correction :=
    (1 / (2 * σ)) *
      Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ))
  let numerator := (t 0) * (g (x 0)).toReal + B[ω] xStar (x 0) + correction
  let n0 : Fin N := ⟨0, hN⟩
  have h_const : ∀ n : Fin N, t n = t 0 := by
    -- The prescribed schedule is constant on the whole `Fin N` prefix.
    intro n
    rw [h_stepsize n, h_stepsize n0]
  have hbase :=
    mirror_c_best_value_gap_le_constant_prefix
      (f := f) (g := g) (ω := ω) (XStar := XStar) (FOpt := FOpt) (Lf := Lf) (σ := σ)
      (x := x) (s := s) (t := t) h_problem hω hω_diff h_nonneg h_traj hxStar hN h_const
  have hprefix_ge_n0 : t n0 ≤ prefixSum := by
    -- The positive initial stepsize is one summand of the denominator.
    dsimp [prefixSum]
    exact
      Finset.single_le_sum
        (f := fun n : Fin N ↦ t n) (s := Finset.univ) (a := n0)
        (fun n _ ↦ le_of_lt (h_traj.stepsize_pos n))
        (by simp : n0 ∈ Finset.univ)
  have hprefix_ge : t 0 ≤ prefixSum := by
    simpa [n0] using hprefix_ge_n0
  have hprefix_pos : 0 < prefixSum := by
    exact lt_of_lt_of_le (h_traj.stepsize_pos 0) hprefix_ge
  have hTheta0_pos : 0 < Theta0 := by
    -- The positive initial stepsize forces the square-root numerator in the textbook rule
    -- to be strictly positive, hence `Theta0 > 0`.
    have hden_pos : 0 < Lf * Real.sqrt (N : ℝ) := by
      exact mul_pos h_problem.Lf_pos (by positivity)
    have hstep0 : 0 < t n0 := h_traj.stepsize_pos 0
    rw [h_stepsize n0] at hstep0
    have hsqrt_pos := (div_pos_iff_of_pos_right hden_pos).mp hstep0
    have hinside_pos : 0 < 2 * Theta0 * σ := Real.sqrt_pos.mp hsqrt_pos
    exact (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).mp
      ((mul_pos_iff_of_pos_right hω.sigma_pos).mp hinside_pos)
  have hβ_pos : 0 < β := by
    dsimp [β]
    have htwoσ_pos : 0 < 2 * σ := by
      nlinarith [hω.sigma_pos]
    have hLf_sq_pos : 0 < Lf ^ (2 : ℕ) := by
      nlinarith [h_problem.Lf_pos]
    exact div_pos hLf_sq_pos htwoσ_pos
  have hsum_le :
      Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) ≤
        Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * Lf ^ (2 : ℕ)) := by
    -- Bound each selected subgradient norm by `Lf` before comparing the correction numerators.
    refine Finset.sum_le_sum ?_
    intro n hn
    have hs_norm : ‖s n‖ ≤ Lf :=
      h_problem.subgradient_norm_le (h_traj.mem_effective_domain n) (h_traj.subgradient_mem n)
    have hs_sq : ‖s n‖ ^ (2 : ℕ) ≤ Lf ^ (2 : ℕ) := by
      nlinarith [hs_norm, norm_nonneg (s n), h_problem.Lf_pos]
    exact mul_le_mul_of_nonneg_left hs_sq (sq_nonneg (t n))
  have hσ_nonneg : 0 ≤ 1 / (2 * σ) := by
    have htwoσ_pos : 0 < 2 * σ := by
      nlinarith [hω.sigma_pos]
    exact le_of_lt (one_div_pos.mpr htwoσ_pos)
  have hcorr_le_beta :
      correction ≤ β * Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ)) := by
    -- Rewrite the correction with the uniform `Lf` bound so the numerator matches the
    -- fixed-iteration objective.
    have hscaled_le :
        correction ≤
          (1 / (2 * σ)) *
            Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * Lf ^ (2 : ℕ)) := by
      dsimp [correction]
      exact mul_le_mul_of_nonneg_left hsum_le hσ_nonneg
    calc
      correction ≤
        (1 / (2 * σ)) *
          Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ) * Lf ^ (2 : ℕ)) := hscaled_le
      _ =
        (1 / (2 * σ)) *
          (Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ)) * Lf ^ (2 : ℕ)) := by
            rw [Finset.sum_mul]
      _ = β * Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ)) := by
            dsimp [β]
            ring
  have hg0_toReal : (g (x 0)).toReal = 0 := by
    simp [h_g0]
  have hhead_le : (t 0) * (g (x 0)).toReal + B[ω] xStar (x 0) ≤ Theta0 := by
    simpa [hg0_toReal] using h_bregman_upper
  have hnum_le :
      numerator ≤ Theta0 + β * Finset.sum Finset.univ (fun n : Fin N ↦ (t n) ^ (2 : ℕ)) := by
    -- The initial penalty vanishes and the remaining terms fit the fixed-iteration numerator.
    dsimp [numerator]
    exact add_le_add hhead_le hcorr_le_beta
  have hratio :
      numerator / prefixSum ≤ fixed_iteration_objective Theta0 β (fun n : Fin N ↦ t n) := by
    -- Divide by the positive denominator to turn the numerator bound into the canonical ratio
    -- objective.
    have hdiv := div_le_div_of_nonneg_right hnum_le (le_of_lt hprefix_pos)
    simpa [prefixSum, β, fixed_iteration_objective] using hdiv
  have h_uniform_steps :
      (fun n : Fin N ↦ t n) = fixed_iteration_uniform_steps (Fin N) Theta0 β := by
    -- Identify the prescribed stepsize with the uniform schedule on `Fin N`.
    simpa [β] using
      (mirrorCRestrictedSteps_eq_fixedIterationUniformSteps
        (Lf := Lf) (σ := σ) Theta0 h_stepsize h_problem.Lf_pos hω.sigma_pos)
  have hvalue :
      fixed_iteration_objective Theta0 β (fun n : Fin N ↦ t n) =
        2 * (Real.sqrt (Theta0 * β) / Real.sqrt (N : ℝ)) := by
    -- Evaluate the fixed-iteration objective on the canonical uniform minimizer.
    rw [h_uniform_steps]
    simpa only [Fintype.card_fin, Real.sqrt_div' (Theta0 * β) (Nat.cast_nonneg N)] using
      (@fixed_iteration_objective_uniform_step_value (Fin N) _ ⟨n0⟩ Theta0 β
        hTheta0_pos hβ_pos)
  have hpred : (N - 1) + 1 = N := by
    simpa [Nat.succ_eq_add_one] using Nat.succ_pred_eq_of_pos hN
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    exact_mod_cast hpred
  have htextbook :
      2 * (Real.sqrt (Theta0 * β) / Real.sqrt (N : ℝ)) =
        Lf * Real.sqrt (2 * Theta0) / (Real.sqrt σ * Real.sqrt (N : ℝ)) := by
    have hbound := mirrorDescentUniformObjectiveValueEqTextbookBound
      Theta0 Lf σ (N - 1) hTheta0_pos h_problem.Lf_pos hω.sigma_pos
    rw [hcast, Real.sqrt_div' _ (Nat.cast_nonneg N),
      Real.sqrt_mul hω.sigma_pos.le] at hbound
    exact hbound
  calc
    best_achieved_function_value (fun y : E ↦ (f y + g y).toReal) x (N - 1) - FOpt
      ≤ numerator / prefixSum := by
          simpa [prefixSum, numerator, correction] using hbase
    _ ≤ fixed_iteration_objective Theta0 β (fun n : Fin N ↦ t n) := hratio
    _ = 2 * (Real.sqrt (Theta0 * β) / Real.sqrt (N : ℝ)) := hvalue
    _ = Lf * Real.sqrt (2 * Theta0) / (Real.sqrt σ * Real.sqrt (N : ℝ)) := htextbook

end

namespace MirrorC

open ReasLib.Analysis.SpecialFunctions.HarmonicTail

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f g ω : E → EReal} {XStar : Set E} {FOpt Lf σ : ℝ}
variable {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}

/-- Along a Mirror-C trajectory with predefined diminishing steps, the accumulated squared
steps weighted by squared subgradient norms, scaled by `1 / (2 * σ)`, are bounded by
the harmonic prefix sum. The composite problem supplies the subgradient norm bound. -/
lemma predefined_correction_le
    (h_problem : IsCompositeMirrorDescentProblem f g XStar FOpt Lf)
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    (h_stepsize : t = mirror_descent_predefined_diminishing_stepsize Lf σ)
    (k : ℕ) :
    (1 / (2 * σ)) *
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) ≤
      harmonicPrefixSum k := by
  -- Bound each summand using the subgradient norm cap and then normalize to the named harmonic sum.
  have hpointwise :
      ∀ n ∈ Finset.range (k + 1),
        (1 / (2 * σ)) * ((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) ≤
          1 / ((n : ℝ) + 1) := by
    intro n hn
    have hs_norm :
        ‖s n‖ ≤ Lf :=
      h_problem.subgradient_norm_le
        (h_traj.mem_effective_domain n) (h_traj.subgradient_mem n)
    have hs_sq : ‖s n‖ ^ (2 : ℕ) ≤ Lf ^ (2 : ℕ) := by
      have hs_mul : ‖s n‖ * ‖s n‖ ≤ Lf * Lf := by
        nlinarith [hs_norm, norm_nonneg (s n), le_of_lt h_problem.Lf_pos]
      simpa [pow_two] using hs_mul
    have hLf_ne : Lf ≠ 0 := ne_of_gt h_problem.Lf_pos
    have hσ_ne : σ ≠ 0 := ne_of_gt hω.sigma_pos
    have hsqrt_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2σ_nonneg : 0 ≤ 2 * σ := by nlinarith [hω.sigma_pos]
    have hn1_nonneg : 0 ≤ (n : ℝ) + 1 := by positivity
    have hsqrt2σ_sq : Real.sqrt (2 * σ) ^ (2 : ℕ) = 2 * σ := Real.sq_sqrt h2σ_nonneg
    have hsqrtn_sq : Real.sqrt ((n : ℝ) + 1) ^ (2 : ℕ) = (n : ℝ) + 1 :=
      Real.sq_sqrt hn1_nonneg
    rw [h_stepsize, mirror_descent_predefined_diminishing_stepsize_apply]
    calc
      (1 / (2 * σ)) *
          ((Real.sqrt (2 * σ) / (Lf * Real.sqrt ((n : ℝ) + 1))) ^ (2 : ℕ) *
            ‖s n‖ ^ (2 : ℕ))
        = ‖s n‖ ^ (2 : ℕ) / (Lf ^ (2 : ℕ) * ((n : ℝ) + 1)) := by
            field_simp [pow_two, hLf_ne, hσ_ne, hsqrt_ne]
            rw [hsqrt2σ_sq, hsqrtn_sq]
      _ ≤ Lf ^ (2 : ℕ) / (Lf ^ (2 : ℕ) * ((n : ℝ) + 1)) := by
            exact div_le_div_of_nonneg_right hs_sq (by positivity)
      _ = 1 / ((n : ℝ) + 1) := by
            field_simp [pow_two, hLf_ne, hn1_ne]
  calc
    (1 / (2 * σ)) *
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ))
      = Finset.sum (Finset.range (k + 1))
          (fun n ↦ (1 / (2 * σ)) * ((t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ))) := by
            rw [Finset.mul_sum]
    _ ≤ Finset.sum (Finset.range (k + 1)) (fun n ↦ 1 / ((n : ℝ) + 1)) := by
          exact Finset.sum_le_sum hpointwise
    _ = harmonicPrefixSum k := by
          rw [← harmonicPrefixSum_eq_sum]

variable [CompleteSpace E]

/-- For a composite Mirror-C trajectory with a differentiable Bregman potential on its
subdifferential domain and a penalty nonnegative on its effective domain, the predefined
diminishing schedule gives an `O(log k / √k)` running-best objective gap for `k ≥ 1`.
The numerator uses the initial Bregman distance to an optimizer and the scaled initial penalty. -/
theorem best_gap_le_predefined
    (h_problem : IsCompositeMirrorDescentProblem f g XStar FOpt Lf)
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_nonneg : ∀ z ∈ effective_domain g, 0 ≤ g z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    {xStar : E} (hxStar : xStar ∈ XStar)
    {k : ℕ} (hk : 1 ≤ k)
    (h_stepsize : t = mirror_descent_predefined_diminishing_stepsize Lf σ) :
    best_achieved_function_value (fun y ↦ (f y + g y).toReal) x k - FOpt ≤
      (Lf / Real.sqrt (2 * σ)) *
        (B[ω] xStar (x 0) +
          (Real.sqrt (2 * σ) / Lf) * (g (x 0)).toReal +
          1 + Real.log ((k : ℝ) + 1)) /
        Real.sqrt ((k : ℝ) + 1) := by
  have _hk : 1 ≤ k := hk
  -- Rewrite the weighted estimate using the harmonic and inverse-square-root prefixes.
  let D :=
    B[ω] xStar (x 0) +
      (Real.sqrt (2 * σ) / Lf) * (g (x 0)).toReal
  have hstepsize_antitone : Antitone t := by
    rw [h_stepsize]
    exact MirrorDescent.antitone_predefined h_problem.Lf_pos
  have hx0_dom : x 0 ∈ effective_domain g := h_traj.mem_effective_domain 0
  have hxStar_dom : xStar ∈ effective_domain g :=
    mirrorCOptimalPoint_memEffectiveDomain
      h_problem.toIsCompositeConvexMinimizationProblem hxStar
  have hB_nonneg : 0 ≤ B[ω] xStar (x 0) := by
    have hquadratic_nonneg : 0 ≤ (σ / 2) * ‖xStar - x 0‖ ^ 2 :=
      mul_nonneg (div_nonneg hω.sigma_pos.le (by norm_num)) (sq_nonneg _)
    refine hquadratic_nonneg.trans ?_
    exact bregmanDistance_lower_quadratic_bound_of_strongConvexOn
      hω.strongConvexOn hxStar_dom hx0_dom
      (hω_diff _ (h_traj.mem_subdifferential_domain 0))
  have hg0_nonneg : 0 ≤ (g (x 0)).toReal := by
    -- The standing nonnegativity assumption on `g` descends from `EReal` to `ℝ`.
    exact EReal.toReal_nonneg (h_nonneg (x 0) hx0_dom)
  have hD_nonneg : 0 ≤ D := by
    have hcoeff_nonneg : 0 ≤ Real.sqrt (2 * σ) / Lf := by
      exact div_nonneg (by positivity) (le_of_lt h_problem.Lf_pos)
    dsimp [D]
    nlinarith
  have hbase :=
    mirror_c_best_value_gap_le
      (h_problem := h_problem.toIsCompositeConvexMinimizationProblem)
      hω hω_diff h_nonneg h_traj hstepsize_antitone hxStar k
  have ht0_eq : t 0 = Real.sqrt (2 * σ) / Lf := by
    rw [h_stepsize, mirror_descent_predefined_diminishing_stepsize_apply]
    simp
  have hcorr :
      (1 / (2 * σ)) *
          Finset.sum (Finset.range (k + 1))
            (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) ≤
        harmonicPrefixSum k :=
    MirrorC.predefined_correction_le h_problem hω h_traj h_stepsize k
  have hsum_eq :
      Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) =
        (Real.sqrt (2 * σ) / Lf) * inverseSqrtPrefixSum k :=
    MirrorDescent.sum_predefined h_stepsize k
  have hInv_nonneg : 0 ≤ inverseSqrtPrefixSum k := by
    rw [inverseSqrtPrefixSum_eq_sum]
    exact Finset.sum_nonneg fun n hn ↦ by positivity
  have hnum_le :
      (t 0) * (g (x 0)).toReal +
          B[ω] xStar (x 0) +
          (1 / (2 * σ)) *
            Finset.sum (Finset.range (k + 1))
              (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ)) ≤
        D + harmonicPrefixSum k := by
    -- Rewrite the initial stepsize and then use the harmonic-prefix correction bound.
    have hcorr_added :=
      add_le_add_left hcorr ((t 0) * (g (x 0)).toReal + B[ω] xStar (x 0))
    simpa [D, ht0_eq, add_assoc, add_left_comm, add_comm] using hcorr_added
  have hratio :
      ((t 0) * (g (x 0)).toReal +
          B[ω] xStar (x 0) +
          (1 / (2 * σ)) *
            Finset.sum (Finset.range (k + 1))
              (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ))) /
        Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) ≤
      (Lf / Real.sqrt (2 * σ)) *
        ((D + harmonicPrefixSum k) / inverseSqrtPrefixSum k) := by
    rw [hsum_eq]
    have hcoeff_nonneg : 0 ≤ Real.sqrt (2 * σ) / Lf := by
      exact div_nonneg (by positivity) (le_of_lt h_problem.Lf_pos)
    have hden_nonneg :
        0 ≤ (Real.sqrt (2 * σ) / Lf) * inverseSqrtPrefixSum k := by
      exact mul_nonneg hcoeff_nonneg hInv_nonneg
    have hdiv :=
      div_le_div_of_nonneg_right hnum_le hden_nonneg
    have hLf_ne : Lf ≠ 0 := ne_of_gt h_problem.Lf_pos
    have h2σ_pos : 0 < 2 * σ := by nlinarith [hω.sigma_pos]
    have hsqrt_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr h2σ_pos
    have hsqrt_ne : Real.sqrt (2 * σ) ≠ 0 := ne_of_gt hsqrt_pos
    calc
      ((t 0) * (g (x 0)).toReal +
            B[ω] xStar (x 0) +
            (1 / (2 * σ)) *
              Finset.sum (Finset.range (k + 1))
                (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ))) /
          ((Real.sqrt (2 * σ) / Lf) * inverseSqrtPrefixSum k)
        ≤ (D + harmonicPrefixSum k) /
            ((Real.sqrt (2 * σ) / Lf) * inverseSqrtPrefixSum k) := hdiv
      _ = (Lf / Real.sqrt (2 * σ)) *
            ((D + harmonicPrefixSum k) / inverseSqrtPrefixSum k) := by
          field_simp [D, hLf_ne, hsqrt_ne]
  have hprefix_ratio :=
    harmonic_prefix_ratio_le_log_bound D hD_nonneg k
  have hscaled :
      (Lf / Real.sqrt (2 * σ)) * ((D + harmonicPrefixSum k) / inverseSqrtPrefixSum k) ≤
        (Lf / Real.sqrt (2 * σ)) *
          ((D + 1 + Real.log ((k : ℝ) + 1)) / Real.sqrt ((k : ℝ) + 1)) := by
    have hcoeff_nonneg : 0 ≤ Lf / Real.sqrt (2 * σ) := by
      exact div_nonneg (le_of_lt h_problem.Lf_pos) (by positivity)
    exact mul_le_mul_of_nonneg_left hprefix_ratio hcoeff_nonneg
  calc
    best_achieved_function_value (fun y ↦ (f y + g y).toReal) x k - FOpt
      ≤ ((t 0) * (g (x 0)).toReal +
            B[ω] xStar (x 0) +
            (1 / (2 * σ)) *
              Finset.sum (Finset.range (k + 1))
                (fun n ↦ (t n) ^ (2 : ℕ) * ‖s n‖ ^ (2 : ℕ))) /
          Finset.sum (Finset.range (k + 1)) (fun n ↦ t n) := hbase
    _ ≤ (Lf / Real.sqrt (2 * σ)) *
          ((D + harmonicPrefixSum k) / inverseSqrtPrefixSum k) := hratio
    _ ≤ (Lf / Real.sqrt (2 * σ)) *
          ((D + 1 + Real.log ((k : ℝ) + 1)) / Real.sqrt ((k : ℝ) + 1)) := hscaled
    _ = (Lf / Real.sqrt (2 * σ)) *
          (B[ω] xStar (x 0) +
            (Real.sqrt (2 * σ) / Lf) * (g (x 0)).toReal +
            1 + Real.log ((k : ℝ) + 1)) /
          Real.sqrt ((k : ℝ) + 1) := by
        simp [D, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- For a composite Mirror-C trajectory with a differentiable Bregman potential on its
subdifferential domain and a penalty nonnegative on its effective domain, the pointwise
stepsize rule `t n = √(2σ) / (L_f √(n + 1))` gives the logarithmic-over-square-root bound
on the running-best objective gap for `k ≥ 1`. -/
theorem best_gap_le_predefined_of_apply
    (h_problem : IsCompositeMirrorDescentProblem f g XStar FOpt Lf)
    (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hω_diff : ∀ z ∈ subdifferential_domain ω,
      DifferentiableAt ℝ (fun w ↦ (ω w).toReal) z)
    (h_nonneg : ∀ z ∈ effective_domain g, 0 ≤ g z)
    (h_traj : is_mirror_c_trajectory f g ω x s t)
    {xStar : E} (hxStar : xStar ∈ XStar)
    {k : ℕ} (hk : 1 ≤ k)
    (h_stepsize :
      ∀ n, t n = Real.sqrt (2 * σ) / (Lf * Real.sqrt ((n : ℝ) + 1))) :
    best_achieved_function_value (fun y ↦ (f y + g y).toReal) x k - FOpt ≤
      (Lf / Real.sqrt (2 * σ)) *
        (B[ω] xStar (x 0) +
          (Real.sqrt (2 * σ) / Lf) * (g (x 0)).toReal +
          1 + Real.log ((k : ℝ) + 1)) /
        Real.sqrt ((k : ℝ) + 1) := by
  apply best_gap_le_predefined
    h_problem hω hω_diff h_nonneg h_traj hxStar hk
  exact (MirrorDescent.predefined_eq_iff).2 h_stepsize

end MirrorC
