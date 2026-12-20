/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import ReasLib.Analysis.Convex.RoundingPotential
public import ReasLib.Analysis.Matrix.EuclideanSeminorm
public import ReasLib.Analysis.Matrix.RoundingUpdate
public import ReasLib.Analysis.Matrix.WeightedGram
import Mathlib.Order.Nat
import Mathlib.Tactic.Linarith

/-!
# Centrally symmetric rounding

A rounding run starts with a positive-definite matrix and chooses a point of the balanced
convex body that maximizes the current matrix dual norm. While the maximum exceeds
`γ √n`, the run moves the matrix toward the outer product of the chosen point using a
coefficient determined by the maximum. The module characterizes the first iterate that
passes the stopping test and shows that the updates preserve the representation as a
convex combination of a fixed finite family of outer products when the chosen points
come from that family.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004),
  Chapter 7.
-/

public section

noncomputable section

open Matrix
open scoped PositiveDefMatrixNorm

variable {n : ℕ}

namespace Matrix

variable {m : ℕ}

/-- A rank-one update of a simplex-weighted Gram matrix toward the outer product of the
selected generator `a j`, with coefficient `α ∈ [0, 1]`, preserves the simplex-weighted
Gram form. The new weights scale each old weight by `1 - α` and add `α` at `j`. -/
theorem exists_simplex_weights_rounding_update
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (weights : Convexity.StdSimplex ℝ (Fin m))
    (j : Fin m) {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_le_one : α ≤ 1) :
    ∃ weights' : Convexity.StdSimplex ℝ (Fin m),
      centralSymmetricRoundingUpdatedMatrix (weightedGram a weights.weights) (a j) α =
        weightedGram a weights'.weights := by
  let weights' := Convexity.convexCombPair (1 - α) α (sub_nonneg.mpr hα_le_one)
    hα_nonneg (sub_add_cancel 1 α) weights (Convexity.StdSimplex.single j)
  have hweights (i : Fin m) :
      weights'.weights i = (1 - α) * weights.weights i + (if j = i then α else 0) := by
    simp only [weights', Convexity.StdSimplex.weights_convexCombPair,
      Convexity.StdSimplex.weights_single, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  refine ⟨weights', ?_⟩
  ext p q
  calc
    centralSymmetricRoundingUpdatedMatrix (weightedGram a weights.weights) (a j) α p q
        = (1 - α) * (∑ i, weights.weights i * (a i p * a i q)) +
            α * (a j p * a j q) := by
              rw [centralSymmetricRoundingUpdatedMatrix_eq]
              simp only [add_apply, smul_apply, smul_eq_mul, weightedGram_apply, vecMulVec_apply]
    _ = (1 - α) * (∑ i, weights.weights i * (a i p * a i q)) +
          ∑ i, (if j = i then α else 0) * (a i p * a i q) := by
            simp [ite_mul]
    _ = ∑ i, ((1 - α) * (weights.weights i * (a i p * a i q)) +
          (if j = i then α else 0) * (a i p * a i q)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = weightedGram a weights'.weights p q := by
          rw [weightedGram_apply]
          apply Finset.sum_congr rfl
          intro i _
          rw [hweights, add_mul, mul_assoc]

/-- If a matrix sequence starts as a convex combination of outer products from a fixed
finite family and each successor blends its predecessor with a selected outer product
from that family using a coefficient in `[0, 1]`, every iterate is a convex combination
of the same outer products. -/
theorem exists_simplex_weights_rounding_iterates
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (G : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (choice : ℕ → Fin m) (α : ℕ → ℝ) (weights0 : Convexity.StdSimplex ℝ (Fin m))
    (hG0 : G 0 = weightedGram a weights0.weights)
    (hα : ∀ k : ℕ, 0 ≤ α k ∧ α k ≤ 1)
    (hGsucc : ∀ k : ℕ,
      G (k + 1) = centralSymmetricRoundingUpdatedMatrix (G k) (a (choice k)) (α k)) :
    ∀ k : ℕ, ∃ weightsk : Convexity.StdSimplex ℝ (Fin m), G k = weightedGram a weightsk.weights := by
  intro k
  induction k with
  | zero => exact ⟨weights0, hG0⟩
  | succ k ih =>
      rcases ih with ⟨weightsk, hweightsk⟩
      rcases exists_simplex_weights_rounding_update a weightsk (choice k)
        (hα k).1 (hα k).2 with ⟨weightsNext, hweightsNext⟩
      refine ⟨weightsNext, ?_⟩
      rw [hGsucc k, hweightsk]
      exact hweightsNext

end Matrix

/-- The maximal `G`-dual norm attained on the convex body `C`, namely
`max {‖g‖*_{G} : g ∈ C}` written as a supremum over `C`. -/
@[expose] def centralSymmetricRoundingRadius
    (C : ConvexBody (EuclideanSpace ℝ (Fin n))) (G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef }) : ℝ :=
  sSup ((fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖[G,*]) '' (C : Set (EuclideanSpace ℝ (Fin n))))

-- Proof sketch: unfold `centralSymmetricRoundingRadius`; the right-hand side is exactly the
-- supremum of `g ↦ ‖g‖*_{G}` over the convex body `C`.
/-- Evaluating `centralSymmetricRoundingRadius C G` gives the supremum of `‖g‖*_{G}` over `g ∈ C`.
-/
theorem centralSymmetricRoundingRadius_eq_sSup
    (C : ConvexBody (EuclideanSpace ℝ (Fin n))) (G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef }) :
    centralSymmetricRoundingRadius C G =
      sSup ((fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖[G,*]) '' (C : Set (EuclideanSpace ℝ (Fin n)))) :=
  rfl

/-- The update coefficient obtained by evaluating the scalar rounding coefficient at the
normalized squared dual radius `r² / n - 1`. -/
@[expose] def centralSymmetricRoundingAlpha
    (C : ConvexBody (EuclideanSpace ℝ (Fin n))) (G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef }) : ℝ :=
  centralSymmetryRoundingAlphaStar n
    (((centralSymmetricRoundingRadius C G) ^ (2 : ℕ)) / (n : ℝ) - 1)

/-- In positive dimension, evaluating `centralSymmetricRoundingAlpha C G` gives the closed-form
coefficient `(r² - n) / (n (r² - 1))` with `r = centralSymmetricRoundingRadius C G`. -/
theorem centralSymmetricRoundingAlpha_eq
    (C : ConvexBody (EuclideanSpace ℝ (Fin n))) (G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef }) (hn : 1 ≤ n) :
    centralSymmetricRoundingAlpha C G =
      ((centralSymmetricRoundingRadius C G) ^ (2 : ℕ) - n) /
        ((n : ℝ) * ((centralSymmetricRoundingRadius C G) ^ (2 : ℕ) - 1)) := by
  -- Convert the positive-dimension hypothesis into the nonvanishing scalar denominator `n ≠ 0`.
  have hn' : (0 : ℝ) < n := by
    have hn1 : (1 : ℝ) ≤ n := by
      exact_mod_cast hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn'
  rw [centralSymmetricRoundingAlpha, centralSymmetryRoundingAlphaStar]
  have hdenom :
      (n : ℝ) * (1 + ((centralSymmetricRoundingRadius C G) ^ (2 : ℕ) / (n : ℝ) - 1)) - 1 =
        (centralSymmetricRoundingRadius C G) ^ (2 : ℕ) - 1 := by
    rw [add_comm 1, sub_add_cancel, mul_div_cancel₀ _ hn0]
  rw [hdenom, div_sub_one hn0, div_div]

/-- A certified run of the centrally symmetric rounding algorithm on a convex body `C`
consists of a positive-definite matrix sequence `Gₖ` and selected maximizers `gₖ ∈ C` such that
`gₖ` attains the maximal `Gₖ`-dual norm on `C`, the initial matrix is the prescribed `G₀`, and
whenever `rₖ = max_{g ∈ C} ‖g‖*_{Gₖ}` exceeds `γ √n` the next matrix is updated by
`Gₖ₊₁ = (1 - αₖ) Gₖ + αₖ gₖ gₖᵀ` with
`αₖ = (rₖ² - n) / (n (rₖ² - 1))`. -/
structure CentralSymmetricRoundingMethod.Run (n : ℕ) where
  /-- The ambient dimension is positive. -/
  one_le_dim : 1 ≤ n
  /-- The convex body `C ⊆ ℝⁿ` to be rounded. -/
  body : ConvexBody (EuclideanSpace ℝ (Fin n))
  /-- The central symmetry assumption on `C`, encoded as balancedness about the origin. -/
  body_balanced : Balanced ℝ (body : Set (EuclideanSpace ℝ (Fin n)))
  /-- The target rounding parameter `γ > 1`. -/
  gamma : ℝ
  /-- The target rounding parameter is strictly greater than one. -/
  one_lt_gamma : 1 < gamma
  /-- The prescribed initial positive-definite matrix `G₀`. -/
  initialMatrix : Matrix (Fin n) (Fin n) ℝ
  /-- The matrix sequence `Gₖ`. -/
  matrix : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- The selected maximizers `gₖ ∈ C`. -/
  maximizer : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Every matrix `Gₖ` is positive definite, so the corresponding weighted dual norm is well
  defined. -/
  matrix_posDef : ∀ k : ℕ, (matrix k).PosDef
  /-- The sequence starts from the prescribed initial matrix `G₀`. -/
  matrix_zero : matrix 0 = initialMatrix
  /-- For each `k`, the selected point `gₖ` lies in `C` and maximizes `g ↦ ‖g‖*_{Gₖ}` on `C`. -/
  maximizer_isMaxOn :
    ∀ k : ℕ,
      let G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef } := ⟨matrix k, matrix_posDef k⟩
      maximizer k ∈ (body : Set (EuclideanSpace ℝ (Fin n))) ∧
        IsMaxOn (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖[G,*])
          (body : Set (EuclideanSpace ℝ (Fin n))) (maximizer k)
  /-- Whenever the current maximal dual radius `rₖ` is larger than `γ √n`, the algorithm performs
  the rank-one update with the rounding coefficient `αₖ`. -/
  matrix_succ_of_gt_threshold :
    ∀ k : ℕ,
      let G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef } := ⟨matrix k, matrix_posDef k⟩
      gamma * Real.sqrt (n : ℝ) < centralSymmetricRoundingRadius body G →
        matrix (k + 1) =
          centralSymmetricRoundingUpdatedMatrix (matrix k) (maximizer k)
            (centralSymmetricRoundingAlpha body G)

/-- A centrally symmetric rounding method is a certified run of weighted rank-one updates. -/
abbrev CentralSymmetricRoundingMethod (n : ℕ) := CentralSymmetricRoundingMethod.Run n

namespace CentralSymmetricRoundingMethod

/-- Construct a centrally symmetric rounding run in positive dimension from a balanced convex
body, a target parameter `γ > 1`, and positive-definite matrix iterates with selected dual-norm
maximizers. The iterates start at the prescribed matrix and satisfy the weighted rank-one update
whenever the current dual radius exceeds `γ √n`. -/
@[expose, reducible] def Run.ofIterates
    (one_le_dim : 1 ≤ n)
    (body : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (body_balanced : Balanced ℝ (body : Set (EuclideanSpace ℝ (Fin n))))
    (gamma : ℝ)
    (one_lt_gamma : 1 < gamma)
    (initialMatrix : Matrix (Fin n) (Fin n) ℝ)
    (matrix : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (maximizer : ℕ → EuclideanSpace ℝ (Fin n))
    (matrix_posDef : ∀ k : ℕ, (matrix k).PosDef)
    (matrix_zero : matrix 0 = initialMatrix)
    (maximizer_isMaxOn :
      ∀ k : ℕ,
      let G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef } := ⟨matrix k, matrix_posDef k⟩
      maximizer k ∈ (body : Set (EuclideanSpace ℝ (Fin n))) ∧
        IsMaxOn (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖[G,*])
          (body : Set (EuclideanSpace ℝ (Fin n))) (maximizer k))
    (matrix_succ_of_gt_threshold :
      ∀ k : ℕ,
      let G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef } := ⟨matrix k, matrix_posDef k⟩
      gamma * Real.sqrt (n : ℝ) < centralSymmetricRoundingRadius body G →
        matrix (k + 1) =
          centralSymmetricRoundingUpdatedMatrix (matrix k) (maximizer k)
            (centralSymmetricRoundingAlpha body G)) :
    CentralSymmetricRoundingMethod.Run n :=
  Run.mk one_le_dim body body_balanced gamma one_lt_gamma initialMatrix matrix maximizer
    matrix_posDef matrix_zero maximizer_isMaxOn matrix_succ_of_gt_threshold

/-- Construct a rounding run from its body, parameters, iterates, maximizers, and laws. -/
abbrev mk
    (one_le_dim : 1 ≤ n)
    (body : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (body_balanced : Balanced ℝ (body : Set (EuclideanSpace ℝ (Fin n))))
    (gamma : ℝ)
    (one_lt_gamma : 1 < gamma)
    (initialMatrix : Matrix (Fin n) (Fin n) ℝ)
    (matrix : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (maximizer : ℕ → EuclideanSpace ℝ (Fin n))
    (matrix_posDef : ∀ k : ℕ, (matrix k).PosDef)
    (matrix_zero : matrix 0 = initialMatrix)
    (maximizer_isMaxOn :
      ∀ k : ℕ,
      let G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef } := ⟨matrix k, matrix_posDef k⟩
      maximizer k ∈ (body : Set (EuclideanSpace ℝ (Fin n))) ∧
        IsMaxOn (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖[G,*])
          (body : Set (EuclideanSpace ℝ (Fin n))) (maximizer k))
    (matrix_succ_of_gt_threshold :
      ∀ k : ℕ,
      let G : { G : Matrix (Fin n) (Fin n) ℝ // G.PosDef } := ⟨matrix k, matrix_posDef k⟩
      gamma * Real.sqrt (n : ℝ) < centralSymmetricRoundingRadius body G →
        matrix (k + 1) =
          centralSymmetricRoundingUpdatedMatrix (matrix k) (maximizer k)
            (centralSymmetricRoundingAlpha body G)) :
    CentralSymmetricRoundingMethod n :=
  Run.ofIterates one_le_dim body body_balanced gamma one_lt_gamma initialMatrix matrix maximizer
    matrix_posDef matrix_zero maximizer_isMaxOn matrix_succ_of_gt_threshold

/-- The ambient dimension of the run is positive. -/
abbrev one_le_dim (method : CentralSymmetricRoundingMethod n) :=
  Run.one_le_dim method

/-- The convex body being rounded. -/
abbrev body (method : CentralSymmetricRoundingMethod n) :=
  Run.body method

/-- The convex body is balanced about the origin. -/
abbrev body_balanced (method : CentralSymmetricRoundingMethod n) :=
  Run.body_balanced method

/-- The target rounding parameter. -/
abbrev gamma (method : CentralSymmetricRoundingMethod n) :=
  Run.gamma method

/-- The target rounding parameter is strictly greater than one. -/
abbrev one_lt_gamma (method : CentralSymmetricRoundingMethod n) :=
  Run.one_lt_gamma method

/-- The prescribed initial matrix. -/
abbrev initialMatrix (method : CentralSymmetricRoundingMethod n) :=
  Run.initialMatrix method

/-- The sequence of matrix iterates. -/
abbrev matrix (method : CentralSymmetricRoundingMethod n) :=
  Run.matrix method

/-- The sequence of selected maximizers of the current dual norm. -/
abbrev maximizer (method : CentralSymmetricRoundingMethod n) :=
  Run.maximizer method

/-- Every matrix iterate is positive definite. -/
abbrev matrix_posDef (method : CentralSymmetricRoundingMethod n) :=
  Run.matrix_posDef method

/-- The zeroth iterate equals the prescribed initial matrix. -/
abbrev matrix_zero (method : CentralSymmetricRoundingMethod n) :=
  Run.matrix_zero method

/-- At each index, the selected point belongs to the body and maximizes the current dual norm. -/
abbrev maximizer_isMaxOn (method : CentralSymmetricRoundingMethod n) :=
  Run.maximizer_isMaxOn method

/-- Above the stopping threshold, the next iterate is given by the weighted rank-one update. -/
abbrev matrix_succ_of_gt_threshold (method : CentralSymmetricRoundingMethod n) :=
  Run.matrix_succ_of_gt_threshold method

/-- The maximal dual radius `rₖ` attached to the `k`-th matrix of the method. -/
@[expose] def radius (method : CentralSymmetricRoundingMethod n) (k : ℕ) : ℝ :=
  centralSymmetricRoundingRadius method.body ⟨method.matrix k, method.matrix_posDef k⟩

-- Proof sketch: unfold `CentralSymmetricRoundingMethod.radius`.
/-- The radius `method.radius k` is the maximal `Gₖ`-dual norm over the body `C`. -/
theorem radius_eq
    (method : CentralSymmetricRoundingMethod n) (k : ℕ) :
    method.radius k =
      centralSymmetricRoundingRadius method.body ⟨method.matrix k, method.matrix_posDef k⟩ :=
  rfl

/-- The update coefficient `αₖ` attached to the `k`-th matrix of the method. -/
@[expose] def alpha (method : CentralSymmetricRoundingMethod n) (k : ℕ) : ℝ :=
  centralSymmetricRoundingAlpha method.body ⟨method.matrix k, method.matrix_posDef k⟩

-- Proof sketch: unfold `CentralSymmetricRoundingMethod.alpha`.
/-- The coefficient at index `k` is the body coefficient for the positive-definite
matrix at that index. -/
theorem alpha_eq
    (method : CentralSymmetricRoundingMethod n) (k : ℕ) :
    method.alpha k =
      centralSymmetricRoundingAlpha method.body ⟨method.matrix k, method.matrix_posDef k⟩ :=
  rfl

/-- The stopping predicate `rₖ ≤ γ √n`. -/
@[expose] def stoppingCriterion (method : CentralSymmetricRoundingMethod n) (k : ℕ) : Prop :=
  method.radius k ≤ method.gamma * Real.sqrt (n : ℝ)

/-- A rounding run terminates when some iterate satisfies the threshold `rₖ ≤ γ √n`. -/
@[expose] def Terminates (method : CentralSymmetricRoundingMethod n) : Prop :=
  ∃ k : ℕ, method.stoppingCriterion k

/-- The least index at which the dual radius is at most the stopping threshold, given termination. -/
@[expose] noncomputable def stoppingIndex
    {method : CentralSymmetricRoundingMethod n}
    (hTerminate : method.Terminates) : ℕ := by
  classical
  exact Nat.find hTerminate

/-- The first stopping index is least with respect to the stopping predicate. -/
theorem stoppingIndex_isLeast
    {method : CentralSymmetricRoundingMethod n}
    (hTerminate : method.Terminates) :
    IsLeast
      {k : ℕ | method.stoppingCriterion k}
      (method.stoppingIndex hTerminate) := by
  classical
  simpa [stoppingIndex] using Nat.isLeast_find hTerminate

/-- The stopping test succeeds at the first accepted iterate. -/
theorem stoppingIndex_spec
    {method : CentralSymmetricRoundingMethod n}
    (hTerminate : method.Terminates) :
    method.stoppingCriterion (method.stoppingIndex hTerminate) :=
  (method.stoppingIndex_isLeast hTerminate).1

/-- The stopping test fails at every earlier iterate. -/
theorem stoppingIndex_min
    {method : CentralSymmetricRoundingMethod n}
    (hTerminate : method.Terminates) {k : ℕ}
    (hk : k < method.stoppingIndex hTerminate) :
    ¬ method.stoppingCriterion k := by
  exact fun hkStop ↦
    (not_le_of_gt hk) ((method.stoppingIndex_isLeast hTerminate).2 hkStop)

/-- Before the first stopping index, the continuation inequality `γ √n < rₖ` holds. -/
theorem threshold_lt_radius_of_lt_stoppingIndex
    {method : CentralSymmetricRoundingMethod n}
    (hTerminate : method.Terminates) {k : ℕ}
    (hk : k < method.stoppingIndex hTerminate) :
    method.gamma * Real.sqrt (n : ℝ) < method.radius k := by
  exact lt_of_not_ge <| by
    simpa [stoppingCriterion] using
      (method.stoppingIndex_min hTerminate hk)

/-- Before the first stopping index, the next matrix is given by the weighted rank-one update. -/
theorem matrix_succ_of_lt_stoppingIndex
    {method : CentralSymmetricRoundingMethod n}
    (hTerminate : method.Terminates) {k : ℕ}
    (hk : k < method.stoppingIndex hTerminate) :
    method.matrix (k + 1) =
      centralSymmetricRoundingUpdatedMatrix (method.matrix k) (method.maximizer k)
        (method.alpha k) := by
  simpa [alpha, radius] using
    method.matrix_succ_of_gt_threshold k
      (method.threshold_lt_radius_of_lt_stoppingIndex hTerminate hk)

end CentralSymmetricRoundingMethod

end
