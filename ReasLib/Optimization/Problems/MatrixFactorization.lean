/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Prod
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.WithBot
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Analysis.Matrix.Frobenius
public import ReasLib.Optimization.Problems.TwoBlockObjective
public import ReasLib.Set.Indicator

/-!
# Nonnegative matrix factorization

This module expresses approximation of a real matrix by a product of two entrywise
nonnegative factors with separate bounds on their regularizers. It gives
characterizations of minimizers for a general discrepancy and for the half-squared
Frobenius residual, with block penalties and constraints represented by
extended-real functions and indicators.

The factor entries can be assembled into a single coordinate vector. The module
also defines the squared-residual loss and its two block gradient formulas.
-/

public section

/-- A pair `p` of entrywise nonnegative factors satisfying the separate regularizer bounds
minimizes the loss exactly when `d A (p.1 * p.2)` is at most `d A (X * Y)` for every feasible
pair `(X, Y)`. The loss `d` is nonnegative and vanishes exactly on equal matrices. It need
neither symmetry nor the triangle inequality. -/
theorem Matrix.isMinOn_nonnegativeFactorization_iff {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin m) (Fin r) ℝ → WithTop ℝ)
    (R₂ : Matrix (Fin r) (Fin n) ℝ → WithTop ℝ) (α β : ℝ)
    (hRank : r < min m n) (hR₁ : LowerSemicontinuous R₁) (hR₂ : LowerSemicontinuous R₂)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (d : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → NNReal)
    (hZero : ∀ U V, d U V = 0 ↔ U = V) :
    let S := (Set.Ici (0 : ℝ)).matrix ∩ (R₁ ⁻¹' Set.Iic (WithTop.some α))
    let T := (Set.Ici (0 : ℝ)).matrix ∩ (R₂ ⁻¹' Set.Iic (WithTop.some β))
    ∀ p ∈ S ×ˢ T, IsMinOn (fun q ↦ d A (q.1 * q.2)) (S ×ˢ T) p ↔
      ∀ X ∈ S, ∀ Y ∈ T, d A (p.1 * p.2) ≤ d A (X * Y) := by
  intro S T p _hp
  -- Express minimality as a comparison over feasible pairs, then split the product quantifier.
  simp only [isMinOn_iff, Set.forall_prod_set]

/-- For a pair of real matrix factors, removing both full-space constraints
`Set.univ` from the entrywise nonnegative factor sets preserves feasibility
and minimality for the half-squared Frobenius residual of their product. -/
theorem Matrix.frobeniusLoss_minimizer_inter_univ_iff {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (candidate : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    let leftCone : Set (Matrix (Fin m) (Fin r) ℝ) := (Set.Ici (0 : ℝ)).matrix
    let rightCone : Set (Matrix (Fin r) (Fin n) ℝ) := (Set.Ici (0 : ℝ)).matrix
    let mfFeasible := Set.prod (leftCone ∩ Set.univ) (rightCone ∩ Set.univ)
    let nmfFeasible := Set.prod leftCone rightCone
    let loss (pair : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :=
      Matrix.frobeniusLoss A (pair.1 * pair.2)
    (candidate ∈ mfFeasible ∧ IsMinOn loss mfFeasible candidate) ↔
      (candidate ∈ nmfFeasible ∧ IsMinOn loss nmfFeasible candidate) := by
  -- Removing the full-space constraints identifies the feasible sets for both predicates.
  simp only [Set.inter_univ]

/-- The weighted penalties on the two factors plus the loss of their product
relative to `A`. The objective is defined on all factor pairs. -/
@[expose] noncomputable def Matrix.penalizedObjective {m r n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin m) (Fin r) ℝ → WithTop ℝ)
    (R₂ : Matrix (Fin r) (Fin n) ℝ → WithTop ℝ)
    (d : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → NNReal)
    (μ₁ μ₂ : ℝ) (factors : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    WithTop ℝ :=
  WithTop.some μ₁ * R₁ factors.1 + WithTop.some μ₂ * R₂ factors.2 +
    WithTop.some (d A (factors.1 * factors.2) : ℝ)

/-- On a pair `(X, Y)`, the objective evaluates to the two weighted penalties
plus the loss `d A (X * Y)`. -/
theorem Matrix.penalizedObjective_apply {m r n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin m) (Fin r) ℝ → WithTop ℝ)
    (R₂ : Matrix (Fin r) (Fin n) ℝ → WithTop ℝ)
    (d : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → NNReal)
    (μ₁ μ₂ : ℝ) (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin n) ℝ) :
    Matrix.penalizedObjective A R₁ R₂ d μ₁ μ₂ (X, Y) =
      WithTop.some μ₁ * R₁ X + WithTop.some μ₂ * R₂ Y +
        WithTop.some (d A (X * Y) : ℝ) := by
  -- Unfolding the objective reduces the two projections of `(X, Y)`.
  rfl

/-- The constrained objective adds the indicators of the two nonnegative feature sublevels
to the loss `d A (X * Y)`. -/
@[expose] noncomputable def Matrix.constrainedObjective {m r n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin m) (Fin r) ℝ → WithTop ℝ)
    (R₂ : Matrix (Fin r) (Fin n) ℝ → WithTop ℝ)
    (d : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → NNReal)
    (α β : ℝ) : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ → WithTop ℝ :=
  let leftFeasible := (Set.Ici (0 : ℝ)).matrix ∩ (R₁ ⁻¹' Set.Iic (WithTop.some α))
  let rightFeasible := (Set.Ici (0 : ℝ)).matrix ∩ (R₂ ⁻¹' Set.Iic (WithTop.some β))
  fun factors ↦ leftFeasible.indicatorTop factors.1 + rightFeasible.indicatorTop factors.2 +
    WithTop.some (d A (factors.1 * factors.2) : ℝ)

/-- The constrained objective at `(X, Y)` is the sum of the two feasibility indicators
and the loss. -/
theorem Matrix.constrainedObjective_apply {m r n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin m) (Fin r) ℝ → WithTop ℝ)
    (R₂ : Matrix (Fin r) (Fin n) ℝ → WithTop ℝ)
    (d : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → NNReal)
    (α β : ℝ) (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin n) ℝ) :
    let leftFeasible := (Set.Ici (0 : ℝ)).matrix ∩ (R₁ ⁻¹' Set.Iic (WithTop.some α))
    let rightFeasible := (Set.Ici (0 : ℝ)).matrix ∩ (R₂ ⁻¹' Set.Iic (WithTop.some β))
    Matrix.constrainedObjective A R₁ R₂ d α β (X, Y) =
      leftFeasible.indicatorTop X + rightFeasible.indicatorTop Y +
        WithTop.some (d A (X * Y) : ℝ) := by
  -- Evaluating at the factor pair reduces to the two indicators and the loss.
  rfl

/-- The penalized objective on the full factor space adds both nonnegativity indicators
to the weighted penalties and loss in `Matrix.penalizedObjective`. -/
@[expose] noncomputable def Matrix.penalizedWithIndicators {m r n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin m) (Fin r) ℝ → WithTop ℝ)
    (R₂ : Matrix (Fin r) (Fin n) ℝ → WithTop ℝ)
    (d : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → NNReal)
    (μ₁ μ₂ : ℝ) : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ → WithTop ℝ :=
  fun factors ↦ Matrix.penalizedObjective A R₁ R₂ d μ₁ μ₂ factors +
    (Set.Ici (0 : ℝ)).matrix.indicatorTop factors.1 +
    (Set.Ici (0 : ℝ)).matrix.indicatorTop factors.2

/-- Each factor contributes its weighted penalty and nonnegativity indicator, with
`d A (X * Y)` as the coupling. -/
theorem Matrix.penalizedWithIndicators_apply {m r n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin m) (Fin r) ℝ → WithTop ℝ)
    (R₂ : Matrix (Fin r) (Fin n) ℝ → WithTop ℝ)
    (d : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → NNReal)
    (μ₁ μ₂ : ℝ) (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin n) ℝ) :
    Matrix.penalizedWithIndicators A R₁ R₂ d μ₁ μ₂ (X, Y) =
      (WithTop.some μ₁ * R₁ X + (Set.Ici (0 : ℝ)).matrix.indicatorTop X) +
      (WithTop.some μ₂ * R₂ Y + (Set.Ici (0 : ℝ)).matrix.indicatorTop Y) +
      WithTop.some (d A (X * Y) : ℝ) := by
  -- Expand the base objective, then pair each weighted penalty with its indicator.
  rw [Matrix.penalizedWithIndicators, Matrix.penalizedObjective_apply]
  ac_rfl

/-- Evaluating the two-block objective at the encoded pair recovers the original
block terms and coupling by canceling each equivalence with its inverse. -/
private lemma PALM.objectiveCompEquiv_apply {Left Right : Type*} {p q : ℕ}
    (leftEntries : Left ≃ EuclideanSpace ℝ (Fin p))
    (rightEntries : Right ≃ EuclideanSpace ℝ (Fin q))
    (f : Left → WithTop ℝ) (g : Right → WithTop ℝ) (H : Left × Right → ℝ)
    (left : Left) (right : Right) :
    (PALM.objective (f ∘ leftEntries.symm) (g ∘ rightEntries.symm)
      (fun entries ↦ H (leftEntries.symm entries.1, rightEntries.symm entries.2)) ∘
      (fun factors ↦ (leftEntries factors.1, rightEntries factors.2))) (left, right) =
      f left + g right + (H (left, right) : WithTop ℝ) := by
  -- Evaluate in coordinates, then cancel each encoding with its inverse.
  simp only [Function.comp_apply, PALM.objective_apply, Equiv.symm_apply_apply]

/-- The constrained matrix factorization objective is the pullback of the PALM
two-block objective along the Euclidean entry encodings. The block terms are
the indicators of entrywise nonnegativity intersected with the respective
regularizer sublevels at `α` and `β`, and the coupling is `d A (X * Y)`. -/
theorem Matrix.constrainedObjective_eq {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin m) (Fin r) ℝ → WithTop ℝ)
    (R₂ : Matrix (Fin r) (Fin n) ℝ → WithTop ℝ)
    (d : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → NNReal)
    (α β : ℝ) (hRank : r < min m n)
    (hR₁ : LowerSemicontinuous R₁) (hR₂ : LowerSemicontinuous R₂)
    (hZero : ∀ U V, d U V = 0 ↔ U = V) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let entryEquiv (rows cols : ℕ) :
        Matrix (Fin rows) (Fin cols) ℝ ≃ EuclideanSpace ℝ (Fin (rows * cols)) :=
      (Equiv.curry (Fin rows) (Fin cols) ℝ).symm.trans
        ((Equiv.piCongrLeft' (fun _ ↦ ℝ) finProdFinEquiv).trans (WithLp.equiv 2 _).symm)
    let leftEntries := entryEquiv m r
    let rightEntries := entryEquiv r n
    let leftFeasible := (Set.Ici (0 : ℝ)).matrix ∩ (R₁ ⁻¹' Set.Iic (WithTop.some α))
    let rightFeasible := (Set.Ici (0 : ℝ)).matrix ∩ (R₂ ⁻¹' Set.Iic (WithTop.some β))
    let f := leftFeasible.indicatorTop
    let g := rightFeasible.indicatorTop
    let H := fun factors : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
      (d A (factors.1 * factors.2) : ℝ)
    Matrix.constrainedObjective A R₁ R₂ d α β =
      PALM.objective (f ∘ leftEntries.symm) (g ∘ rightEntries.symm)
        (fun entries ↦ H (leftEntries.symm entries.1, rightEntries.symm entries.2)) ∘
      (fun factors ↦ (leftEntries factors.1, rightEntries factors.2)) := by
  -- Compare the two objectives at an arbitrary factor pair.
  intro entryEquiv leftEntries rightEntries leftFeasible rightFeasible f g H
  funext factors
  rcases factors with ⟨left, right⟩
  -- The constrained objective is defined using exactly these two indicators.
  exact (PALM.objectiveCompEquiv_apply leftEntries rightEntries f g H left right).symm

/-- The penalized matrix factorization objective with nonnegativity indicators is
the pullback of the PALM two-block objective along the Euclidean entry encodings.
Each block term adds its weighted regularizer to its nonnegativity indicator,
and the coupling is `d A (X * Y)`. -/
theorem Matrix.penalizedWithIndicators_eq {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin m) (Fin r) ℝ → WithTop ℝ)
    (R₂ : Matrix (Fin r) (Fin n) ℝ → WithTop ℝ)
    (d : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → NNReal)
    (μ₁ μ₂ : ℝ) (hRank : r < min m n)
    (hR₁ : LowerSemicontinuous R₁) (hR₂ : LowerSemicontinuous R₂)
    (hZero : ∀ U V, d U V = 0 ↔ U = V) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    let entryEquiv (rows cols : ℕ) :
        Matrix (Fin rows) (Fin cols) ℝ ≃ EuclideanSpace ℝ (Fin (rows * cols)) :=
      (Equiv.curry (Fin rows) (Fin cols) ℝ).symm.trans
        ((Equiv.piCongrLeft' (fun _ ↦ ℝ) finProdFinEquiv).trans (WithLp.equiv 2 _).symm)
    let leftEntries := entryEquiv m r
    let rightEntries := entryEquiv r n
    let f := fun X ↦ WithTop.some μ₁ * R₁ X + (Set.Ici (0 : ℝ)).matrix.indicatorTop X
    let g := fun Y ↦ WithTop.some μ₂ * R₂ Y + (Set.Ici (0 : ℝ)).matrix.indicatorTop Y
    let H := fun factors : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
      (d A (factors.1 * factors.2) : ℝ)
    Matrix.penalizedWithIndicators A R₁ R₂ d μ₁ μ₂ =
      PALM.objective (f ∘ leftEntries.symm) (g ∘ rightEntries.symm)
        (fun entries ↦ H (leftEntries.symm entries.1, rightEntries.symm entries.2)) ∘
      (fun factors ↦ (leftEntries factors.1, rightEntries factors.2)) := by
  -- Recover the block terms and coupling at an arbitrary factor pair.
  intro entryEquiv leftEntries rightEntries f g H
  funext factors
  rcases factors with ⟨left, right⟩
  refine Eq.trans ?_ (PALM.objectiveCompEquiv_apply leftEntries rightEntries f g H left right).symm
  -- Evaluate the original objective and regroup each penalty with its indicator.
  rw [Matrix.penalizedWithIndicators, Matrix.penalizedObjective_apply]
  dsimp only [f, g, H]
  ac_rfl

/-- The feasible minimizers of the weighted factor-penalty objective over pairs of
entrywise nonnegative matrices. -/
@[expose] noncomputable def Matrix.penalizedFactorization {m r n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin m) (Fin r) ℝ → WithTop ℝ)
    (R₂ : Matrix (Fin r) (Fin n) ℝ → WithTop ℝ)
    (d : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → NNReal)
    (μ₁ μ₂ : ℝ) : Set (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :=
  let leftCone : Set (Matrix (Fin m) (Fin r) ℝ) := (Set.Ici (0 : ℝ)).matrix
  let rightCone : Set (Matrix (Fin r) (Fin n) ℝ) := (Set.Ici (0 : ℝ)).matrix
  let feasible := leftCone ×ˢ rightCone
  {p ∈ feasible | IsMinOn (Matrix.penalizedObjective A R₁ R₂ d μ₁ μ₂) feasible p}

/-- For real matrix factors with rank below both data dimensions, lower semicontinuous
penalties, a loss vanishing exactly on equal matrices, and positive weights, membership
in the penalized factorization set means both factors are entrywise nonnegative
and their objective value is at most that of every entrywise nonnegative pair. -/
theorem Matrix.mem_penalizedFactorization_iff {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin m) (Fin r) ℝ → WithTop ℝ)
    (R₂ : Matrix (Fin r) (Fin n) ℝ → WithTop ℝ)
    (d : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → NNReal)
    (hRank : r < min m n) (hR₁ : LowerSemicontinuous R₁) (hR₂ : LowerSemicontinuous R₂)
    (hZero : ∀ U V, d U V = 0 ↔ U = V) (μ₁ μ₂ : ℝ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (candidate : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    let leftCone : Set (Matrix (Fin m) (Fin r) ℝ) := (Set.Ici (0 : ℝ)).matrix
    let rightCone : Set (Matrix (Fin r) (Fin n) ℝ) := (Set.Ici (0 : ℝ)).matrix
    let objective := Matrix.penalizedObjective A R₁ R₂ d μ₁ μ₂
    candidate ∈ Matrix.penalizedFactorization A R₁ R₂ d μ₁ μ₂ ↔
      candidate ∈ leftCone ×ˢ rightCone ∧
        ∀ X ∈ leftCone, ∀ Y ∈ rightCone,
          objective candidate ≤ objective (X, Y) := by
  intro leftCone rightCone objective
  -- Keep candidate feasibility and express minimality as a comparison over both cones.
  change (candidate ∈ leftCone ×ˢ rightCone ∧
    IsMinOn objective (leftCone ×ˢ rightCone) candidate) ↔ _
  simp only [isMinOn_iff, Set.forall_prod_set]

namespace NMF

open scoped Matrix.Norms.Frobenius

universe u v w

variable {rows : Type u} {rank : Type v} {cols : Type w}

/-- Split the real coordinates into the entries of the left and right matrix factors. -/
@[expose] def factorEquiv :
    (((rows × rank) ⊕ (rank × cols)) → ℝ) ≃ Matrix rows rank ℝ × Matrix rank cols ℝ :=
  (Equiv.sumArrowEquivProdArrow (rows × rank) (rank × cols) ℝ).trans
    (Equiv.prodCongr ((Equiv.curry rows rank ℝ).trans Matrix.of)
      ((Equiv.curry rank cols ℝ).trans Matrix.of))

/-- The left factor reads coordinates from the left block. -/
theorem factorEquiv_fst_apply (point : ((rows × rank) ⊕ (rank × cols)) → ℝ)
    (row : rows) (mid : rank) : (factorEquiv point).1 row mid = point (Sum.inl (row, mid)) := by
  -- The first projection restricts to the left summand and curries the index pair.
  rfl

/-- The right factor reads coordinates from the right block. -/
theorem factorEquiv_snd_apply (point : ((rows × rank) ⊕ (rank × cols)) → ℝ)
    (mid : rank) (col : cols) : (factorEquiv point).2 mid col = point (Sum.inr (mid, col)) := by
  -- The second projection restricts to the right summand and curries the index pair.
  rfl

variable {m : Type u} {r : Type v} {n : Type w}
variable [Fintype m] [Fintype r] [Fintype n]

/-- The half-squared Frobenius loss between the data matrix and the product of the factors. -/
@[expose] noncomputable def loss (A : Matrix m n ℝ) (X : Matrix m r ℝ)
    (Y : Matrix r n ℝ) : ℝ :=
  Matrix.frobeniusLoss A (X * Y)

/-- The factorization loss in terms of the Frobenius norm of the residual. -/
theorem loss_def (A : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix r n ℝ) :
    loss A X Y = (1 / 2 : ℝ) * ‖A - X * Y‖ ^ (2 : ℕ) := by
  -- The matrix loss compares the data directly with the product of the factors.
  rfl

/-- The matrix formula for the gradient with respect to the left factor. -/
@[expose] noncomputable def leftGradient (A : Matrix m n ℝ) (X : Matrix m r ℝ)
    (Y : Matrix r n ℝ) : Matrix m r ℝ :=
  (X * Y - A) * Y.transpose

/-- The left gradient is the residual multiplied on the right by the transposed right factor. -/
theorem leftGradient_def (A : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix r n ℝ) :
    leftGradient A X Y = (X * Y - A) * Y.transpose := by
  -- The defining formula multiplies the residual by the transpose on the right.
  rfl

/-- The matrix formula for the gradient with respect to the right factor. -/
@[expose] noncomputable def rightGradient (A : Matrix m n ℝ) (X : Matrix m r ℝ)
    (Y : Matrix r n ℝ) : Matrix r n ℝ :=
  X.transpose * (X * Y - A)

/-- The right gradient is the residual multiplied on the left by the transposed left factor. -/
theorem rightGradient_def (A : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix r n ℝ) :
    rightGradient A X Y = X.transpose * (X * Y - A) := by
  -- The defining formula multiplies the residual by the transpose on the left.
  rfl

end NMF
