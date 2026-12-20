/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Ellipsoid.RoundingDeterminant
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-sided ellipsoid rounding

A run records centers and positive-definite shape matrices for a convex set with nonempty
interior. At each step a point maximizing the dual distance from the current center
determines the radius. If the radius exceeds `γ n`, the algorithm shifts the center along
the maximizing displacement and applies a rank-one correction to the rescaled shape matrix.

The run lemmas identify the normalized radius excess used by the update and give the
boundary case of the stopping test in dimension one.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 7.
-/

public section

noncomputable section

open Matrix
open scoped PositiveDefMatrixNorm

namespace OneSidedRounding

variable {n : ℕ}

/-- The `G`-dual distance from `g` to the center `v`, namely `‖g - v‖[G,*]`. -/
abbrev dualDistance
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (v g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖g - v‖[G,*]

/-- Expanding `dualDistance G v g` gives the inverse-matrix formula for the
underlying weighted dual norm. -/
theorem dualDistance_eq_sqrt_inner_inv
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (v g : EuclideanSpace ℝ (Fin n)) :
    dualDistance G v g =
      Real.sqrt (inner ℝ (g - v) ((Matrix.toEuclideanLin G.1⁻¹) (g - v))) := by
  simpa [dualDistance] using
    positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv G (g - v)

/-- The supremum of the `G`-dual distances from the center `v` to points of `C`. -/
@[expose] def radius
    (C : Set (EuclideanSpace ℝ (Fin n))) (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef})
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup (dualDistance G v '' C)

/-- Evaluating `radius C G v` gives the supremum of the current
`G`-dual distance over `C`. -/
@[simp]
theorem radius_eq_sSup
    (C : Set (EuclideanSpace ℝ (Fin n))) (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef})
    (v : EuclideanSpace ℝ (Fin n)) :
    radius C G v =
      sSup (dualDistance G v '' C) :=
  rfl

/-- The argmax set of the current `G`-dual distance from the center `v` over the set `C`.
-/
abbrev argmax
    (C : Set (EuclideanSpace ℝ (Fin n))) (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef})
    (v : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {g | g ∈ C ∧ IsMaxOn (dualDistance G v) C g}

/-- Membership in `argmax C G v` means that `g` lies in `C` and maximizes
the current `G`-dual distance on `C`. -/
@[simp]
theorem mem_argmax_iff
    {C : Set (EuclideanSpace ℝ (Fin n))} {G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}}
    {v g : EuclideanSpace ℝ (Fin n)} :
    g ∈ argmax C G v ↔
      g ∈ C ∧ IsMaxOn (dualDistance G v) C g :=
  Iff.rfl

/-- The coefficient
`β = α / r + ((r - 1) / 2)^2 * (α / r)^2`
used in the rank-one shape update. -/
@[expose] def beta (dim : ℕ) (r : ℝ) : ℝ :=
  alphaStar dim r / r +
    (((r - 1) / 2) ^ (2 : ℕ)) * ((alphaStar dim r / r) ^ (2 : ℕ))

/-- The center update
`v₊ = v + α ((r - 1) / (2 r)) (g - v)` at radius `r`. -/
@[expose] def nextCenter
    (dim : ℕ) (r : ℝ) (v g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  v + (alphaStar dim r * ((r - 1) / (2 * r))) • (g - v)

/-- The shape-matrix update
`G₊ = (1 - α) G + β (g - v) (g - v)ᵀ` at radius `r`. -/
@[expose] def nextShape
    (dim : ℕ) (r : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (v g : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - alphaStar dim r) • G +
    beta dim r • Matrix.vecMulVec (g - v) (g - v)

/-- The stopping predicate `r ≤ γ n` at radius `r`. -/
@[expose] def shouldStop (gamma : ℝ) (dim : ℕ) (r : ℝ) : Prop :=
  r ≤ gamma * (dim : ℝ)

/-- A one-sided iterative scheme for computing a `γ n`-rounding of a convex set `C`
with nonempty interior consists of a parameter `γ > 1`, initial data `v₀ ∈ ℝⁿ` and `G₀ ≻ 0`,
sequences of centers `v_k`, positive-definite shape matrices `G_k`, and maximizers
`g_k ∈ argmax_{g ∈ C} ‖g - v_k‖_{G_k}^*`, where
`r_k = max_{g ∈ C} ‖g - v_k‖_{G_k}^*` is the corresponding maximal value, such that whenever
`r_k > γ n` the updates for `v_{k+1}` and `G_{k+1}` use
`α_k = (2 / (n + 1)) ((r_k - n) / (r_k - 1))` and
`β_k = α_k / r_k + ((r_k - 1) / 2)^2 (α_k / r_k)^2`. -/
structure Run
    (C : Set (EuclideanSpace ℝ (Fin n))) (gamma : ℝ) (v0 : EuclideanSpace ℝ (Fin n))
    (G0 : Matrix (Fin n) (Fin n) ℝ) where
  /-- The ambient set `C` is convex. -/
  convexSet : Convex ℝ C
  /-- The ambient convex set `C` has nonempty interior. -/
  interior_nonempty : (interior C).Nonempty
  /-- The rounding parameter satisfies `γ > 1`. -/
  gamma_one_lt : 1 < gamma
  /-- The center sequence `v₀, v₁, v₂, ...`. -/
  center : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The shape-matrix sequence `G₀, G₁, G₂, ...`. -/
  shape : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- The chosen maximizers `g₀, g₁, g₂, ...`. -/
  maximizer : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The center sequence starts from the prescribed initial point `v₀`. -/
  center_zero : center 0 = v0
  /-- The shape sequence starts from the prescribed initial matrix `G₀`. -/
  shape_zero : shape 0 = G0
  /-- Every shape matrix `G_k` is positive definite. -/
  shape_posDef : ∀ k : ℕ, (shape k).PosDef
  /-- Each chosen point `g_k` lies in the canonical argmax set of the current `G_k`-dual distance
  on `C`. -/
  maximizer_mem_argmax :
    ∀ k : ℕ,
      let G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef} := ⟨shape k, shape_posDef k⟩
      maximizer k ∈ argmax C G (center k)
  /-- If the stopping test fails at step `k`, then the next center is updated by
  `v_{k+1} = v_k + α_k ((r_k - 1) / (2 r_k)) (g_k - v_k)`, where
  `r_k = max_{g ∈ C} ‖g - v_k‖_{G_k}^*`. -/
  center_succ :
    ∀ k : ℕ,
      let G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef} := ⟨shape k, shape_posDef k⟩
      let r := radius C G (center k)
      ¬ shouldStop gamma n r →
        center (k + 1) =
          nextCenter n r (center k) (maximizer k)
  /-- If the stopping test fails at step `k`, then the next shape matrix is updated by
  `G_{k+1} = (1 - α_k) G_k + β_k (g_k - v_k) (g_k - v_k)ᵀ`, where
  `r_k = max_{g ∈ C} ‖g - v_k‖_{G_k}^*`. -/
  shape_succ :
    ∀ k : ℕ,
      let G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef} := ⟨shape k, shape_posDef k⟩
      let r := radius C G (center k)
      ¬ shouldStop gamma n r →
        shape (k + 1) =
          nextShape n r (shape k) (center k) (maximizer k)

namespace Run

/-- The current positive-definite shape matrix, bundled with its positive-definiteness proof. -/
@[expose] def currentShape
    {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : Run C gamma v0 G0) (k : ℕ) :
    {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef} :=
  ⟨algorithm.shape k, algorithm.shape_posDef k⟩

/-- The supremal `G_k`-dual distance from `v_k` to `C`, attained at the chosen maximizer. -/
@[expose] def radius
    {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : Run C gamma v0 G0) (k : ℕ) : ℝ :=
  OneSidedRounding.radius C (algorithm.currentShape k) (algorithm.center k)

/-- The canonical one-sided step quantity `σₖ = (rₖ - n) / (n + 1)`, attached to the current
shape `Gₖ` and maximizer displacement `gₖ - vₖ`. -/
abbrev oneSidedRoundingSigma
    {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : Run C gamma v0 G0) (k : ℕ) : ℝ :=
  _root_.oneSidedRoundingSigma
    (algorithm.currentShape k) (algorithm.maximizer k - algorithm.center k)

/-- The stopping predicate `r_k ≤ γ n` at step `k`. -/
@[expose] def stoppingCriterion
    {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : Run C gamma v0 G0) (k : ℕ) : Prop :=
  shouldStop gamma n (algorithm.radius k)

/-- The initial shape matrix `G₀` is positive definite, derived from the persistent positive
definiteness of the shape sequence. -/
theorem initial_shape_posDef
    {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : Run C gamma v0 G0) :
    G0.PosDef := by
  simpa [algorithm.shape_zero] using algorithm.shape_posDef 0

/-- Each chosen point `g_k` lies in the canonical argmax set of the current `G_k`-dual distance.
-/
theorem maximizer_mem_argmax_set
    {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : Run C gamma v0 G0) (k : ℕ) :
    algorithm.maximizer k ∈
      argmax C (algorithm.currentShape k) (algorithm.center k) := by
  simpa [currentShape] using algorithm.maximizer_mem_argmax k

/-- For each step `k`, the chosen point `g_k` lies in `C` and maximizes the current `G_k`-dual
distance on `C`. -/
theorem maximizer_mem_and_isMaxOn
    {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : Run C gamma v0 G0) (k : ℕ) :
    algorithm.maximizer k ∈ C ∧
      IsMaxOn
        (dualDistance (algorithm.currentShape k) (algorithm.center k))
        C
        (algorithm.maximizer k) := by
  simpa using algorithm.maximizer_mem_argmax_set k

/-- If the stopping test fails at step `k`, the next center is given by the one-sided center update. -/
theorem center_succ_of_not_stopping
    {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : Run C gamma v0 G0) {k : ℕ}
    (hk : ¬ algorithm.stoppingCriterion k) :
    algorithm.center (k + 1) =
      nextCenter n (algorithm.radius k)
        (algorithm.center k) (algorithm.maximizer k) := by
  simpa [stoppingCriterion, radius, currentShape] using algorithm.center_succ k hk

/-- If the stopping test fails at step `k`, the next shape matrix is given by the
one-sided rank-one update. -/
theorem shape_succ_of_not_stopping
    {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ} {v0 : EuclideanSpace ℝ (Fin n)}
    {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : Run C gamma v0 G0) {k : ℕ}
    (hk : ¬ algorithm.stoppingCriterion k) :
    algorithm.shape (k + 1) =
      nextShape n (algorithm.radius k)
        (algorithm.shape k) (algorithm.center k) (algorithm.maximizer k) := by
  simpa [stoppingCriterion, radius, currentShape] using algorithm.shape_succ k hk

variable {C : Set (EuclideanSpace ℝ (Fin n))} {gamma : ℝ}
  {v0 : EuclideanSpace ℝ (Fin n)} {G0 : Matrix (Fin n) (Fin n) ℝ}

/-- The chosen maximizer attains the supremal dual distance from the center at step `k`. -/
theorem maximizer_dualDistance_eq_radius (algorithm : Run C gamma v0 G0) (k : ℕ) :
    OneSidedRounding.dualDistance (algorithm.currentShape k) (algorithm.center k)
      (algorithm.maximizer k) = algorithm.radius k := by
  obtain ⟨hgC, hmax⟩ := algorithm.maximizer_mem_and_isMaxOn k
  rw [Run.radius, OneSidedRounding.radius_eq_sSup]
  exact ((IsMaxOn.isLUB hgC hmax).csSup_eq ⟨_, ⟨_, hgC, rfl⟩⟩).symm

/-- The normalized step excess `σₖ` equals `(rₖ - n) / (n + 1)` at the run radius `rₖ`. -/
theorem sigma_eq_radius (algorithm : Run C gamma v0 G0) (k : ℕ) :
    algorithm.oneSidedRoundingSigma k =
      (algorithm.radius k - (n : ℝ)) / ((n : ℝ) + 1) := by
  change (OneSidedRounding.dualDistance (algorithm.currentShape k) (algorithm.center k)
    (algorithm.maximizer k) - (n : ℝ)) / ((n : ℝ) + 1) = _
  rw [algorithm.maximizer_dualDistance_eq_radius]

/-- In dimension one, the step excess is half the difference between the radius and one. -/
theorem sigma_eq_half_radius_sub_one_of_dim_one
    (algorithm : Run C gamma v0 G0) (hn : n = 1) (k : ℕ) :
    algorithm.oneSidedRoundingSigma k = (algorithm.radius k - 1) / 2 := by
  subst n
  norm_num [algorithm.sigma_eq_radius]

/-- In dimension one, if the stopping test holds and the step excess is at least
`(n / (n + 1)) (γ - 1)`, the radius is `γ` and the step excess is `(γ - 1) / 2`. -/
theorem radius_eq_gamma_at_stopping_boundary_of_dim_one
    (algorithm : Run C gamma v0 G0)
    (hn : n = 1) {k : ℕ}
    (hsigma :
      ((n : ℝ) / (n + 1 : ℝ)) * (gamma - 1) ≤ algorithm.oneSidedRoundingSigma k)
    (hstop : algorithm.stoppingCriterion k) :
    algorithm.radius k = gamma ∧
      algorithm.oneSidedRoundingSigma k = (gamma - 1) / 2 := by
  have hsigma_eq := sigma_eq_half_radius_sub_one_of_dim_one algorithm hn k
  have hn_real : (n : ℝ) = 1 := by
    exact_mod_cast hn
  have hratio :
      ((n : ℝ) / (n + 1 : ℝ)) * (gamma - 1) = (gamma - 1) / 2 := by
    rw [hn_real]
    ring
  have hradius_ge : gamma ≤ algorithm.radius k := by
    rw [hsigma_eq, hratio] at hsigma
    linarith
  have hradius_le : algorithm.radius k ≤ gamma := by
    rw [OneSidedRounding.Run.stoppingCriterion, OneSidedRounding.shouldStop,
      hn_real] at hstop
    simpa using hstop
  have hradius_eq : algorithm.radius k = gamma := le_antisymm hradius_le hradius_ge
  refine ⟨hradius_eq, ?_⟩
  rw [hsigma_eq, hradius_eq]

/-- A continuing step shifts the center along the maximizer displacement, scaled by
`((rₖ - 1) / (2 rₖ)) α*`. -/
theorem center_succ_eq_oneSidedShift_of_not_stopping
    (algorithm : Run C gamma v0 G0)
    {k : ℕ} (hk : ¬ algorithm.stoppingCriterion k) :
    algorithm.center (k + 1) =
      algorithm.center k +
        ((((algorithm.radius k - 1) / (2 * algorithm.radius k)) *
          oneSidedRoundingAlphaStar (algorithm.currentShape k)
            (algorithm.maximizer k - algorithm.center k)) •
          (algorithm.maximizer k - algorithm.center k)) := by
  have halpha :
      oneSidedRoundingAlphaStar (algorithm.currentShape k)
          (algorithm.maximizer k - algorithm.center k) =
        OneSidedRounding.alphaStar n (algorithm.radius k) :=
    congrArg (OneSidedRounding.alphaStar n) (algorithm.maximizer_dualDistance_eq_radius k)
  rw [algorithm.center_succ_of_not_stopping hk, OneSidedRounding.nextCenter, halpha]
  simp only [mul_comm (OneSidedRounding.alphaStar n (algorithm.radius k))]

/-- A continuing step updates the shape by the one-sided rank-one matrix formula at the
maximizer displacement and the step size `α*`. -/
theorem shape_succ_eq_updatedMatrix_of_not_stopping
    (algorithm : Run C gamma v0 G0)
    {k : ℕ} (hk : ¬ algorithm.stoppingCriterion k) :
    algorithm.shape (k + 1) =
      oneSidedRoundingUpdatedMatrix (algorithm.currentShape k)
        (algorithm.maximizer k - algorithm.center k)
        (oneSidedRoundingAlphaStar (algorithm.currentShape k)
          (algorithm.maximizer k - algorithm.center k)) := by
  have hr : ‖algorithm.maximizer k - algorithm.center k‖[algorithm.currentShape k,*] =
      algorithm.radius k :=
    algorithm.maximizer_dualDistance_eq_radius k
  have halpha :
      oneSidedRoundingAlphaStar (algorithm.currentShape k)
          (algorithm.maximizer k - algorithm.center k) =
        OneSidedRounding.alphaStar n (algorithm.radius k) :=
    congrArg (OneSidedRounding.alphaStar n) hr
  rw [algorithm.shape_succ_of_not_stopping hk, OneSidedRounding.nextShape,
    oneSidedRoundingUpdatedMatrix_def, halpha, hr, OneSidedRounding.beta, Run.currentShape]

end Run

end OneSidedRounding

end
