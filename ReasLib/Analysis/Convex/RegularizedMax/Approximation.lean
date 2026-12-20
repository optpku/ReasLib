/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RegularizedMax
public import ReasLib.Analysis.Convex.ProxRegularizer
import Mathlib.Tactic.Linarith

/-!
# Approximation by prox-regularized maxima

Subtracting a nonnegative prox penalty with weight `μ ≥ 0` lowers the
supremum over the dual feasible set. If the prox function has a normalized
feasible minimizer and is bounded above by `D₂`, the gap is at most
`μ * D₂` uniformly over primal points. The module also gives bounds in terms
of the supremum of the prox values on the dual set.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 6.
* Yurii Nesterov, *Smooth minimization of non-smooth functions* (2005),
  Section 2.
-/

public section

universe u v

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private theorem smoothedPrimalObjectiveMaximand_le_zeroSmoothed
    {A : E₁ →L[ℝ] StrongDual ℝ E₂} {Q₂ : Set E₂} {hatφ d₂ : E₂ → ℝ} {μ : ℝ} {u₀ : E₂}
    (hμ : 0 ≤ μ) (hu₀ : NesterovIsProxCenter Q₂ d₂ u₀) (x : E₁) {u : E₂} (hu : u ∈ Q₂) :
    smoothedPrimalObjectiveMaximand A hatφ d₂ μ x u ≤
      smoothedPrimalObjectiveMaximand A hatφ d₂ 0 x u := by
  rw [smoothedPrimalObjectiveMaximand, smoothedPrimalObjectiveMaximand]
  have hd₂_nonneg : 0 ≤ d₂ u := by
    have hmin := (isMinOn_iff.mp hu₀.isMinOn) u hu
    simpa [hu₀.value_eq_zero] using hmin
  nlinarith [mul_nonneg hμ hd₂_nonneg]

private theorem zeroSmoothedMaximand_le_smoothed_add_budget
    {A : E₁ →L[ℝ] StrongDual ℝ E₂} {Q₂ : Set E₂} {hatφ d₂ : E₂ → ℝ} {μ D₂ : ℝ}
    (hμ : 0 ≤ μ) (hD₂ : ∀ u ∈ Q₂, d₂ u ≤ D₂) (x : E₁) {u : E₂} (hu : u ∈ Q₂) :
    smoothedPrimalObjectiveMaximand A hatφ d₂ 0 x u ≤
      smoothedPrimalObjectiveMaximand A hatφ d₂ μ x u + μ * D₂ := by
  rw [smoothedPrimalObjectiveMaximand, smoothedPrimalObjectiveMaximand]
  have hmul : μ * d₂ u ≤ μ * D₂ := mul_le_mul_of_nonneg_left (hD₂ u hu) hμ
  linarith

omit [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] in
private theorem smoothedPrimalObjective_budget_nonneg
    {Q₂ : Set E₂} {d₂ : E₂ → ℝ} {μ D₂ : ℝ} {u₀ : E₂}
    (hμ : 0 ≤ μ) (hu₀ : NesterovIsProxCenter Q₂ d₂ u₀) (hD₂ : ∀ u ∈ Q₂, d₂ u ≤ D₂) :
    0 ≤ μ * D₂ := by
  have hD₂_nonneg : 0 ≤ D₂ := by
    have hbound := hD₂ u₀ hu₀.mem
    simpa [hu₀.value_eq_zero] using hbound
  exact mul_nonneg hμ hD₂_nonneg

section

variable
  {A : E₁ →L[ℝ] StrongDual ℝ E₂} {Q₂ : Set E₂} {hatφ d₂ : E₂ → ℝ}
  {μ D₂ : ℝ} {u₀ : E₂}

-- Proof sketch: compare the zero-smoothed and `μ`-smoothed maximands pointwise on `Q₂`, then pass
-- to the corresponding suprema. The prox-center normalization supplies `0 ≤ μ D₂` in the
-- unbounded-above fallback branch of the real `sSup` API.
/-- For a nonnegative smoothing parameter `μ`, suppose `u₀` minimizes the prox-function
`d₂` on `Q₂`, belongs to `Q₂`, and satisfies `d₂ u₀ = 0`. If `d₂ u ≤ D₂` for every
`u ∈ Q₂`, then the zero-offset objectives satisfy `f_μ(x) ≤ f₀(x)` and
`f₀(x) - μ * D₂ ≤ f_μ(x)`. -/
theorem smoothedPrimalObjective_sandwich
    (hμ : 0 ≤ μ) (hu₀ : NesterovIsProxCenter Q₂ d₂ u₀) (hD₂ : ∀ u ∈ Q₂, d₂ u ≤ D₂)
    (x : E₁) :
    smoothedPrimalObjective A Q₂ 0 hatφ d₂ 0 x ≥
      smoothedPrimalObjective A Q₂ 0 hatφ d₂ μ x ∧
    smoothedPrimalObjective A Q₂ 0 hatφ d₂ μ x ≥
      smoothedPrimalObjective A Q₂ 0 hatφ d₂ 0 x - μ * D₂ := by
  let S0 := smoothedPrimalObjectiveMaximand A hatφ d₂ 0 x '' Q₂
  let Sμ := smoothedPrimalObjectiveMaximand A hatφ d₂ μ x '' Q₂
  simp only [smoothedPrimalObjective_apply, Pi.zero_apply, zero_add]
  change sSup S0 ≥ sSup Sμ ∧ sSup Sμ ≥ sSup S0 - μ * D₂
  have hQ : Q₂.Nonempty := ⟨u₀, hu₀.mem⟩
  have hμD₂ : 0 ≤ μ * D₂ := smoothedPrimalObjective_budget_nonneg hμ hu₀ hD₂
  by_cases hS0 : BddAbove S0
  · have hSμ : BddAbove Sμ := by
      refine ⟨sSup S0, ?_⟩
      rintro y ⟨u, hu, rfl⟩
      exact
        (smoothedPrimalObjectiveMaximand_le_zeroSmoothed hμ hu₀ x hu).trans
          (le_csSup hS0 (Set.mem_image_of_mem _ hu))
    have hsSup_upper : sSup Sμ ≤ sSup S0 := by
      refine csSup_le ?_ ?_
      · simpa [Sμ] using hQ.image (smoothedPrimalObjectiveMaximand A hatφ d₂ μ x)
      · rintro y ⟨u, hu, rfl⟩
        exact
          (smoothedPrimalObjectiveMaximand_le_zeroSmoothed hμ hu₀ x hu).trans
            (le_csSup hS0 (Set.mem_image_of_mem _ hu))
    have hsSup_lower : sSup S0 ≤ sSup Sμ + μ * D₂ := by
      refine csSup_le ?_ ?_
      · simpa [S0] using hQ.image (smoothedPrimalObjectiveMaximand A hatφ d₂ 0 x)
      · rintro y ⟨u, hu, rfl⟩
        exact
          (zeroSmoothedMaximand_le_smoothed_add_budget hμ hD₂ x hu).trans
            (by
              simpa [add_comm, add_left_comm, add_assoc] using
                add_le_add_right (le_csSup hSμ (Set.mem_image_of_mem _ hu)) (μ * D₂))
    constructor
    · exact hsSup_upper
    · exact sub_le_iff_le_add.mpr hsSup_lower
  · have hSμ : ¬ BddAbove Sμ := by
      intro hSμ
      apply hS0
      refine ⟨sSup Sμ + μ * D₂, ?_⟩
      rintro y ⟨u, hu, rfl⟩
      exact
        (zeroSmoothedMaximand_le_smoothed_add_budget hμ hD₂ x hu).trans
          (by
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_right (le_csSup hSμ (Set.mem_image_of_mem _ hu)) (μ * D₂))
    constructor
    · rw [Real.sSup_of_not_bddAbove hS0, Real.sSup_of_not_bddAbove hSμ]
    · rw [Real.sSup_of_not_bddAbove hS0, Real.sSup_of_not_bddAbove hSμ]
      linarith

/-- If `μ` is nonnegative and `d₂` has a normalized feasible prox-center on `Q₂` and
upper bound `D₂` there, the pointwise absolute difference between the zero-offset objectives at
smoothing parameters `μ` and `0` is at most `μ * D₂`. -/
theorem smoothedPrimalObjective_abs_sub_le
    (hμ : 0 ≤ μ) (hu₀ : NesterovIsProxCenter Q₂ d₂ u₀) (hD₂ : ∀ u ∈ Q₂, d₂ u ≤ D₂)
    (x : E₁) :
    |smoothedPrimalObjective A Q₂ 0 hatφ d₂ μ x -
        smoothedPrimalObjective A Q₂ 0 hatφ d₂ 0 x| ≤
      μ * D₂ := by
  rcases smoothedPrimalObjective_sandwich hμ hu₀ hD₂ x with ⟨hupper, hlower⟩
  refine abs_le.2 ?_
  constructor
  · linarith
  · linarith [sub_nonpos.mpr hupper]

-- Proof sketch: `NesterovIsProxCenter` and the budget hypothesis give `0 ≤ μ D₂`; then apply
-- `Real.sSup_le` to the range of the pointwise absolute error bound.
/-- If `μ` is nonnegative and `d₂` has a normalized feasible prox-center on `Q₂` and
upper bound `D₂` there, the real supremum over all primal points of the absolute difference
between the zero-offset objectives at smoothing parameters `μ` and `0` is at most `μ * D₂`. -/
theorem smoothedPrimalObjective_sSup_abs_sub_le
    (hμ : 0 ≤ μ) (hu₀ : NesterovIsProxCenter Q₂ d₂ u₀) (hD₂ : ∀ u ∈ Q₂, d₂ u ≤ D₂) :
    sSup
        (Set.range fun x ↦
          |smoothedPrimalObjective A Q₂ 0 hatφ d₂ μ x -
              smoothedPrimalObjective A Q₂ 0 hatφ d₂ 0 x|) ≤
      μ * D₂ := by
  have hμD₂ : 0 ≤ μ * D₂ := smoothedPrimalObjective_budget_nonneg hμ hu₀ hD₂
  refine Real.sSup_le ?_ hμD₂
  rintro y ⟨x, rfl⟩
  exact smoothedPrimalObjective_abs_sub_le hμ hu₀ hD₂ x

end

/-- Boundedness of the smoothed image set from boundedness of the unsmoothed one. -/
private lemma bddAbove_regularizedImage {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ) (μ : ℝ) (x : E1)
    (hbdd0x : BddAbove ((fun u => A x u - phihat u) '' Q2)) (hμ : 0 ≤ μ)
    (hd2_nonneg : ∀ u ∈ Q2, 0 ≤ d2 u) :
    BddAbove ((fun u => A x u - phihat u - μ * d2 u) '' Q2) := by
  rcases hbdd0x with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro r hr
  rcases hr with ⟨u, hu, rfl⟩
  have hle : A x u - phihat u - μ * d2 u ≤ A x u - phihat u := by
    have hnonneg : 0 ≤ μ * d2 u := mul_nonneg hμ (hd2_nonneg u hu)
    exact sub_le_self _ hnonneg
  have hM' : A x u - phihat u ≤ M := hM ⟨u, hu, rfl⟩
  exact hle.trans hM'

private theorem zeroSmoothedMaximand_eq
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (φ d : E₂ → ℝ) (x : E₁) :
    smoothedPrimalObjectiveMaximand A φ d 0 x = (fun u => A x u - φ u) := by
  funext u
  rw [smoothedPrimalObjectiveMaximand, zero_mul, sub_zero]

/-- With a nonnegative prox function on the dual feasible set and `μ ≥ 0`,
the objective at smoothing parameter zero is at most the smoothed objective
plus `μ` times the supremum of the prox values, when both zero-parameter and
prox slice images are bounded above. -/
theorem smoothedPrimalObjective_zero_le_add_proxSup
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q : Set E₂) (f : E₁ → ℝ)
    (φ d : E₂ → ℝ) (μ : ℝ) (hμ : 0 ≤ μ) (hd : ∀ u ∈ Q, 0 ≤ d u)
    (x : E₁) (hbase : BddAbove ((fun u => A x u - φ u) '' Q))
    (hprox : BddAbove (d '' Q)) :
    smoothedPrimalObjective A Q f φ d 0 x ≤
      smoothedPrimalObjective A Q f φ d μ x + μ * sSup (d '' Q) := by
  rcases Q.eq_empty_or_nonempty with hQ | hQ
  · simp [hQ, Real.sSup_empty]
  let g := smoothedPrimalObjectiveMaximand A φ d μ x
  have hg : BddAbove (g '' Q) := by
    exact bddAbove_regularizedImage Q A φ d μ x hbase hμ hd
  have hs : sSup ((fun u => A x u - φ u) '' Q) ≤ sSup (g '' Q) + μ * sSup (d '' Q) := by
    refine csSup_le (hQ.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hv : g u ≤ sSup (g '' Q) := le_csSup hg ⟨u, hu, rfl⟩
    have regValue_le_proxSup : d u ≤ sSup (d '' Q) :=
      le_csSup hprox (Set.mem_image_of_mem d hu)
    have hp := mul_le_mul_of_nonneg_left regValue_le_proxSup hμ
    dsimp [g, smoothedPrimalObjectiveMaximand] at hv
    linarith
  rw [smoothedPrimalObjective_apply, zeroSmoothedMaximand_eq]
  change f x + sSup ((fun u => A x u - φ u) '' Q) ≤
    (f x + sSup (g '' Q)) + μ * sSup (d '' Q)
  rw [add_assoc]
  exact add_le_add le_rfl hs

/-- Smoothed max-function is bounded above by the unsmoothed max-function. -/
private lemma regularizedSup_le_baseSup {E1 E2 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] (Q2 : Set E2)
    (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ) (μ : ℝ) (x : E1)
    (hbdd0x : BddAbove ((fun u => A x u - phihat u) '' Q2)) (hμ : 0 ≤ μ)
    (hd2_nonneg : ∀ u ∈ Q2, 0 ≤ d2 u) :
    sSup ((fun u => A x u - phihat u - μ * d2 u) '' Q2) ≤
      sSup ((fun u => A x u - phihat u) '' Q2) := by
  classical
  by_cases hQ2 : Q2 = ∅
  · simp [hQ2]
  · have hne : ((fun u => A x u - phihat u - μ * d2 u) '' Q2).Nonempty := by
      rcases (Set.nonempty_iff_ne_empty.mpr hQ2) with ⟨u, hu⟩
      exact ⟨A x u - phihat u - μ * d2 u, ⟨u, hu, rfl⟩⟩
    refine csSup_le hne ?_
    intro r hr
    rcases hr with ⟨u, hu, rfl⟩
    have hle_base : A x u - phihat u - μ * d2 u ≤ A x u - phihat u := by
      have hnonneg : 0 ≤ μ * d2 u := mul_nonneg hμ (hd2_nonneg u hu)
      exact sub_le_self _ hnonneg
    have hle_sup :
        A x u - phihat u ≤ sSup ((fun u => A x u - phihat u) '' Q2) := by
      exact le_csSup hbdd0x ⟨u, hu, rfl⟩
    exact hle_base.trans hle_sup

/-- Unsmooth max-function is bounded by the smoothed max plus `μ * D2`. -/
private lemma baseSup_le_regularizedSup_add_proxSup {E1 E2 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] (Q2 : Set E2)
    (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ) (μ : ℝ) (x : E1)
    (hbdd0x : BddAbove ((fun u => A x u - phihat u) '' Q2)) (hbdd_d2 : BddAbove (d2 '' Q2))
    (hμ : 0 ≤ μ) (hd2_nonneg : ∀ u ∈ Q2, 0 ≤ d2 u) :
    sSup ((fun u => A x u - phihat u) '' Q2) ≤
      sSup ((fun u => A x u - phihat u - μ * d2 u) '' Q2) + μ * sSup (d2 '' Q2) := by
  have hmax : smoothedPrimalObjectiveMaximand A phihat d2 μ x =
      (fun u => A x u - phihat u - μ * d2 u) := by
    funext u
    rw [smoothedPrimalObjectiveMaximand]
  have h :=
    smoothedPrimalObjective_zero_le_add_proxSup A Q2 0 phihat d2 μ hμ hd2_nonneg x hbdd0x hbdd_d2
  simp only [smoothedPrimalObjective_apply, Pi.zero_apply, zero_add] at h
  rwa [zeroSmoothedMaximand_eq, hmax] at h

/-- For a nonnegative parameter `μ` and nonnegative prox values on `Q2`, the smoothed
maximum lies below the unsmoothed supremum with error at most `μ * sSup (d2 '' Q2)`.
The unsmoothed slice images and the prox image are assumed bounded above. -/
theorem smoothedMaxFunction_bounds {E1 E2 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] (Q2 : Set E2)
    (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ) (μ : ℝ)
    (hμ : 0 ≤ μ) (hd2_nonneg : ∀ u ∈ Q2, 0 ≤ d2 u)
    (hbdd0 : ∀ x, BddAbove ((fun u => A x u - phihat u) '' Q2))
    (hbdd_d2 : BddAbove (d2 '' Q2)) :
    let D2 : ℝ := sSup (d2 '' Q2)
    let f0 : E1 → ℝ := fun x => sSup ((fun u => A x u - phihat u) '' Q2)
    let fμ : E1 → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    ∀ x : E1, fμ x ≤ f0 x ∧ f0 x ≤ fμ x + μ * D2 := by
  classical
  intro D2 f0 fμ x
  have h_le :
      sSup ((fun u => A x u - phihat u - μ * d2 u) '' Q2) ≤
        sSup ((fun u => A x u - phihat u) '' Q2) :=
    regularizedSup_le_baseSup Q2 A phihat d2 μ x (hbdd0 x) hμ hd2_nonneg
  have h_ge :
      sSup ((fun u => A x u - phihat u) '' Q2) ≤
        sSup ((fun u => A x u - phihat u - μ * d2 u) '' Q2) + μ * sSup (d2 '' Q2) :=
    baseSup_le_regularizedSup_add_proxSup Q2 A phihat d2 μ x (hbdd0 x) hbdd_d2 hμ hd2_nonneg
  refine ⟨?_, ?_⟩
  · simpa [D2, f0, fμ, SmoothedMaxFunction] using h_le
  · simpa [D2, f0, fμ, SmoothedMaxFunction] using h_ge
