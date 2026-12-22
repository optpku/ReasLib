/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import ReasLib.LinearAlgebra.Matrix.PosSemidef.NonnegativeCombination
public import ReasLib.LinearAlgebra.Matrix.QuadraticPolarization
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.History
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Positive semidefinite tests for finite-memory ADMM certificates

A finite-memory certificate combines a quadratic storage function on
recent ADMM states with weighted lag terms and directed convex
interpolation gaps. One positive semidefinite matrix tests whether the
drop in storage dominates the supply expression on each scalar history.
The other, together with a balance identity for the gap weights, gives a
lower bound that controls the newest state.

Both test matrices are jointly affine in the multiplier step size and
the storage matrix when the other certificate data are fixed. This
allows certificates with common weights at two endpoints to certify
the whole closed interval.
-/

@[expose] public section

open scoped BigOperators NNReal

namespace ADMM.FiniteMemory

universe u

noncomputable section

/-- Evaluation at one scalar state coordinate is a linear map. -/
private def stateCoordinate {n : ℕ} (i : Fin n × Fin 2) :
    (((Fin n × Fin 2) → ℝ) →ₗ[ℝ] ℝ) :=
  LinearMap.proj i

/-- Scalar interpolation positions form linear maps of the state history. -/
private def interpolationPositionLinear {ℓ : ℕ} (b : Block) (i : Option (Fin ℓ)) :
    (((Fin (ℓ + 1) × Fin 2) → ℝ) →ₗ[ℝ] ℝ) :=
  match i with
  | none => 0
  | some j => match b with
    | .F => stateCoordinate (j.castSucc, 0) + stateCoordinate (j.castSucc, 1) -
        stateCoordinate (j.succ, 1)
    | .J => stateCoordinate (j.castSucc, 0)

/-- Applying the interpolation-position linear map recovers `interpolationPosition`. -/
private lemma interpolationPositionLinear_apply {ℓ : ℕ} (b : Block)
    (i : Option (Fin ℓ)) (Z : (Fin (ℓ + 1) × Fin 2) → ℝ) :
    interpolationPositionLinear b i Z = interpolationPosition b i Z := by
  -- Both optional-index cases reduce to coordinate projections.
  cases i with
  | none => simp [interpolationPositionLinear, interpolationPosition]
  | some j =>
      cases b <;> simp [interpolationPositionLinear, interpolationPosition, stateCoordinate]

/-- Scalar interpolation normals form linear maps of the state history. -/
private def interpolationNormalLinear {ℓ : ℕ} (γ : ℝ) (b : Block)
    (i : Option (Fin ℓ)) : (((Fin (ℓ + 1) × Fin 2) → ℝ) →ₗ[ℝ] ℝ) :=
  match i with
  | none => 0
  | some j => match b with
    | .F => stateCoordinate (j.succ, 0) - γ • stateCoordinate (j.succ, 1) -
        interpolationPositionLinear .F i
    | .J => γ • stateCoordinate (j.succ, 1) + stateCoordinate (j.castSucc, 1) -
        stateCoordinate (j.succ, 1)

/-- Applying the interpolation-normal linear map recovers `interpolationNormal`. -/
private lemma interpolationNormalLinear_apply {ℓ : ℕ} (γ : ℝ) (b : Block)
    (i : Option (Fin ℓ)) (Z : (Fin (ℓ + 1) × Fin 2) → ℝ) :
    interpolationNormalLinear γ b i Z = interpolationNormal γ b i Z := by
  -- Both optional-index cases reduce to scalar coordinate arithmetic.
  cases i with
  | none => simp [interpolationNormalLinear, interpolationNormal]
  | some j =>
      cases b <;> simp [interpolationNormalLinear, interpolationNormal,
        interpolationPositionLinear_apply, stateCoordinate]

/-- The negative product in a directed interpolation gap is a quadratic form. -/
private def directedGapQuadraticForm {ℓ : ℕ} (γ : ℝ) (b : Block)
    (i j : Option (Fin ℓ)) : QuadraticForm ℝ ((Fin (ℓ + 1) × Fin 2) → ℝ) :=
  -QuadraticMap.linMulLin (interpolationNormalLinear γ b j)
    (interpolationPositionLinear b i - interpolationPositionLinear b j)

/-- The directed-gap quadratic form evaluates to the negative normal-position product. -/
private lemma directedGapQuadraticForm_apply {ℓ : ℕ} (γ : ℝ) (b : Block)
    (i j : Option (Fin ℓ)) (Z : (Fin (ℓ + 1) × Fin 2) → ℝ) :
    directedGapQuadraticForm γ b i j Z =
      -interpolationNormal γ b j Z *
        (interpolationPosition b i Z - interpolationPosition b j Z) := by
  -- Evaluate the product form and then identify its two linear factors.
  simp only [directedGapQuadraticForm, neg_apply,
    QuadraticMap.linMulLin_apply, LinearMap.sub_apply,
    interpolationNormalLinear_apply, interpolationPositionLinear_apply]
  ring

/-- The symmetric matrix representing one directed convexity-gap inner-product term. -/
def gapMatrix {ℓ : ℕ} (γ : ℝ) (b : Block) (i j : Option (Fin ℓ)) :
    Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ :=
  Matrix.ofQuadraticEvaluation fun Z ↦
    -interpolationNormal γ b j Z *
      (interpolationPosition b i Z - interpolationPosition b j Z)

/-- `gapMatrix` evaluates to the negative inner-product part of a directed convexity gap. -/
theorem gapMatrix_quadratic {ℓ : ℕ} (γ : ℝ) (b : Block)
    (i j : Option (Fin ℓ)) (Z : (Fin (ℓ + 1) × Fin 2) → ℝ) :
    (∑ a, ∑ d, gapMatrix γ b i j a d * Z a * Z d) =
      -interpolationNormal γ b j Z *
        (interpolationPosition b i Z - interpolationPosition b j Z) := by
  -- Replace the concrete gap expression by its quadratic-form interface.
  have gap_function :
      (fun X ↦ -interpolationNormal γ b j X *
        (interpolationPosition b i X - interpolationPosition b j X)) =
      fun X ↦ directedGapQuadraticForm γ b i j X := by
    funext X
    exact (directedGapQuadraticForm_apply γ b i j X).symm
  rw [gapMatrix, gap_function,
    Matrix.ofQuadraticEvaluation_quadraticForm_apply,
    directedGapQuadraticForm_apply]

/-- A residual coordinate is a linear functional on scalar histories. -/
private def stateResidualLinear {ℓ : ℕ} (j : Fin (ℓ + 1)) :
    (((Fin (ℓ + 2) × Fin 2) → ℝ) →ₗ[ℝ] ℝ) :=
  stateCoordinate (j.castSucc, 1) - stateCoordinate (j.succ, 1)

/-- Applying the residual linear functional recovers `residual`. -/
private lemma stateResidualLinear_apply {ℓ : ℕ} (j : Fin (ℓ + 1))
    (Z : (Fin (ℓ + 2) × Fin 2) → ℝ) : stateResidualLinear j Z = residual Z j := by
  -- The two linear projections are the adjacent residual coordinates.
  simp [stateResidualLinear, stateCoordinate, residual]

/-- A blockwise graph position is a linear functional on scalar histories. -/
private def stateGraphPositionLinear {ℓ : ℕ} (b : Block) (j : Fin (ℓ + 1)) :
    (((Fin (ℓ + 2) × Fin 2) → ℝ) →ₗ[ℝ] ℝ) :=
  match b with
  | .F => stateCoordinate (j.castSucc, 0) + stateResidualLinear j
  | .J => stateCoordinate (j.castSucc, 0)

/-- Applying the graph-position linear functional recovers `graphPosition`. -/
private lemma stateGraphPositionLinear_apply {ℓ : ℕ} (b : Block) (j : Fin (ℓ + 1))
    (Z : (Fin (ℓ + 2) × Fin 2) → ℝ) :
    stateGraphPositionLinear b j Z = graphPosition b Z j := by
  -- Each block reduces to its coordinate formula and the residual interface.
  cases b <;> simp [stateGraphPositionLinear, stateCoordinate, graphPosition,
    stateResidualLinear_apply]

/-- A blockwise graph normal is a linear functional on scalar histories. -/
private def stateGraphNormalLinear {ℓ : ℕ} (γ : ℝ) (b : Block) (j : Fin (ℓ + 1)) :
    (((Fin (ℓ + 2) × Fin 2) → ℝ) →ₗ[ℝ] ℝ) :=
  match b with
  | .F => stateCoordinate (j.succ, 0) - γ • stateCoordinate (j.succ, 1) -
      stateGraphPositionLinear .F j
  | .J => γ • stateCoordinate (j.succ, 1) + stateResidualLinear j

/-- Applying the graph-normal linear functional recovers `graphNormal`. -/
private lemma stateGraphNormalLinear_apply {ℓ : ℕ} (γ : ℝ) (b : Block)
    (j : Fin (ℓ + 1)) (Z : (Fin (ℓ + 2) × Fin 2) → ℝ) :
    stateGraphNormalLinear γ b j Z = graphNormal γ b Z j := by
  -- Each block reduces to its coordinate formula and the position/residual interfaces.
  cases b <;> simp [stateGraphNormalLinear, stateCoordinate, graphNormal,
    stateGraphPositionLinear_apply, stateResidualLinear_apply]

/-- The scalar finite-memory supply is a quadratic form on histories. -/
private def supplyQuadraticForm {ℓ : ℕ} (γ ω ε : ℝ)
    (lagMinus lagPlus : Block → Fin ℓ → NNReal) :
    QuadraticForm ℝ ((Fin (ℓ + 2) × Fin 2) → ℝ) :=
  ω • (QuadraticMap.linMulLin (stateGraphNormalLinear γ .F 0)
      (stateGraphPositionLinear .F 0) +
    QuadraticMap.linMulLin (stateGraphNormalLinear γ .J 0)
      (stateGraphPositionLinear .J 0)) +
  ε • QuadraticMap.linMulLin (stateResidualLinear 0) (stateResidualLinear 0) +
  ∑ b : Block, ∑ d : Fin ℓ,
    ((lagMinus b d : ℝ) • QuadraticMap.linMulLin (stateGraphNormalLinear γ b 0)
        (stateGraphPositionLinear b 0 - stateGraphPositionLinear b d.succ) +
      (lagPlus b d : ℝ) • QuadraticMap.linMulLin (stateGraphNormalLinear γ b d.succ)
        (stateGraphPositionLinear b d.succ - stateGraphPositionLinear b 0))

/-- Evaluating the supply quadratic form gives the scalar supply expression. -/
private lemma supplyQuadraticForm_apply {ℓ : ℕ} (γ ω ε : ℝ)
    (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (Z : (Fin (ℓ + 2) × Fin 2) → ℝ) :
    supplyQuadraticForm γ ω ε lagMinus lagPlus Z =
      supply γ ω ε lagMinus lagPlus Z := by
  -- Evaluate every quadratic product through its named linear factors.
  simp only [supplyQuadraticForm, add_apply, smul_apply,
    QuadraticMap.linMulLin_apply, sum_apply, LinearMap.sub_apply,
    stateGraphNormalLinear_apply, stateGraphPositionLinear_apply,
    stateResidualLinear_apply]
  rw [supply_apply]
  simp [Real.norm_eq_abs, sq_abs]
  ring_nf
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro d hd
  ring

/-- The matrix quadratic form evaluates to `quadraticStorage` on scalar histories. -/
private lemma matrixQuadraticForm_apply {ℓ : ℕ}
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (Z : (Fin (ℓ + 1) × Fin 2) → ℝ) :
    Matrix.toQuadraticForm' P Z = quadraticStorage P Z := by
  -- Expand the matrix bilinear form and commute scalar factors entrywise.
  rw [quadraticStorage_apply]
  have toBilin : Matrix.toQuadraticForm' P Z = Matrix.toBilin' P Z Z := rfl
  rw [toBilin, Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp
  ring

/-- The scalar expression `V_previous - V_current - S` on an `ℓ + 2`-pair history. -/
def descentExpression {ℓ : ℕ} (γ ω ε : ℝ)
    (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (Z : (Fin (ℓ + 2) × Fin 2) → ℝ) : ℝ :=
  quadraticStorage P (fun i ↦ Z (i.1.succ, i.2)) -
    quadraticStorage P (fun i ↦ Z (i.1.castSucc, i.2)) -
      supply γ ω ε lagMinus lagPlus Z

/-- Evaluation formula for `V_previous - V_current - S`. -/
theorem descentExpression_apply {ℓ : ℕ} (γ ω ε : ℝ)
    (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (Z : (Fin (ℓ + 2) × Fin 2) → ℝ) :
    descentExpression γ ω ε lagMinus lagPlus P Z =
      quadraticStorage P (fun i ↦ Z (i.1.succ, i.2)) -
        quadraticStorage P (fun i ↦ Z (i.1.castSucc, i.2)) -
          supply γ ω ε lagMinus lagPlus Z := by
  -- The expression is defined as previous storage minus current storage and supply.
  rfl

/-- Dropping the newest state pair is a linear map of histories. -/
private def previousHistoryLinear {ℓ : ℕ} :
    (((Fin (ℓ + 2) × Fin 2) → ℝ) →ₗ[ℝ] ((Fin (ℓ + 1) × Fin 2) → ℝ)) :=
  LinearMap.pi fun i ↦ stateCoordinate (i.1.succ, i.2)

/-- Keeping the newest state pairs is a linear map of histories. -/
private def currentHistoryLinear {ℓ : ℕ} :
    (((Fin (ℓ + 2) × Fin 2) → ℝ) →ₗ[ℝ] ((Fin (ℓ + 1) × Fin 2) → ℝ)) :=
  LinearMap.pi fun i ↦ stateCoordinate (i.1.castSucc, i.2)

/-- The previous-history map discards the newest state pair pointwise. -/
private lemma previousHistoryLinear_apply {ℓ : ℕ}
    (Z : (Fin (ℓ + 2) × Fin 2) → ℝ) :
    previousHistoryLinear Z = fun i ↦ Z (i.1.succ, i.2) := by
  -- Extensionality reduces the history map to a coordinate projection.
  funext i
  rfl

/-- The current-history map retains the newest state pairs pointwise. -/
private lemma currentHistoryLinear_apply {ℓ : ℕ}
    (Z : (Fin (ℓ + 2) × Fin 2) → ℝ) :
    currentHistoryLinear Z = fun i ↦ Z (i.1.castSucc, i.2) := by
  -- Extensionality reduces the history map to a coordinate projection.
  funext i
  rfl

/-- The scalar descent expression is represented by a quadratic form. -/
private def descentQuadraticForm {ℓ : ℕ} (γ ω ε : ℝ)
    (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ) :
    QuadraticForm ℝ ((Fin (ℓ + 2) × Fin 2) → ℝ) :=
  (Matrix.toQuadraticForm' P).comp previousHistoryLinear -
    (Matrix.toQuadraticForm' P).comp currentHistoryLinear -
      supplyQuadraticForm γ ω ε lagMinus lagPlus

/-- Evaluating the descent quadratic form gives `descentExpression`. -/
private lemma descentQuadraticForm_apply {ℓ : ℕ} (γ ω ε : ℝ)
    (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (Z : (Fin (ℓ + 2) × Fin 2) → ℝ) :
    descentQuadraticForm γ ω ε lagMinus lagPlus P Z =
      descentExpression γ ω ε lagMinus lagPlus P Z := by
  -- Evaluate the two history shifts and the supply through their interfaces.
  simp only [descentQuadraticForm, sub_apply, QuadraticMap.comp_apply,
    previousHistoryLinear_apply, currentHistoryLinear_apply,
    matrixQuadraticForm_apply, supplyQuadraticForm_apply]
  rw [descentExpression_apply]

/-- The concrete order-`2(ℓ+2)` matrix for the universal scalar descent test. -/
def descentMatrix {ℓ : ℕ} (γ ω ε : ℝ)
    (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ) :
    Matrix (Fin (ℓ + 2) × Fin 2) (Fin (ℓ + 2) × Fin 2) ℝ :=
  Matrix.ofQuadraticEvaluation (descentExpression γ ω ε lagMinus lagPlus P)

/-- Evaluation of the descent-test matrix on a scalar state history. -/
theorem descentMatrix_quadratic {ℓ : ℕ} (γ ω ε : ℝ)
    (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (Z : (Fin (ℓ + 2) × Fin 2) → ℝ) :
    (∑ i, ∑ j, descentMatrix γ ω ε lagMinus lagPlus P i j * Z i * Z j) =
      descentExpression γ ω ε lagMinus lagPlus P Z := by
  -- Replace the descent expression by its quadratic-form interface before polarizing.
  have descent_function : descentExpression γ ω ε lagMinus lagPlus P =
      fun X ↦ descentQuadraticForm γ ω ε lagMinus lagPlus P X := by
    funext X
    symm
    exact descentQuadraticForm_apply γ ω ε lagMinus lagPlus P X
  rw [descentMatrix, descent_function, Matrix.ofQuadraticEvaluation_quadraticForm_apply]

/-- The diagonal matrix selecting the current `η` and `w` coordinates. -/
def currentMatrix {ℓ : ℕ} :
    Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ := fun i j ↦
  if i = j ∧ i.1 = 0 then 1 else 0

/-- Entry formula for the matrix selecting the current state pair. -/
theorem currentMatrix_apply {ℓ : ℕ} (i j : Fin (ℓ + 1) × Fin 2) :
    currentMatrix i j = if i = j ∧ i.1 = 0 then 1 else 0 := by
  -- The selector entry is exactly its defining conditional.
  rfl

/-- The current-coordinate selector evaluates to the squared norm of the newest state pair. -/
private lemma currentMatrix_quadratic {ℓ : ℕ}
    (Z : (Fin (ℓ + 1) × Fin 2) → ℝ) :
    (∑ a, ∑ d, currentMatrix a d * Z a * Z d) =
      Z (0, 0) ^ 2 + Z (0, 1) ^ 2 := by
  -- The diagonal condition kills every coordinate except `(0, 0)` and `(0, 1)`.
  simp only [currentMatrix_apply]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, pow_two]
  have zero_ne_succ (i : Fin ℓ) : (0 : Fin (ℓ + 1)) ≠ i.succ :=
    Ne.symm i.succ_ne_zero
  simp [zero_ne_succ]

/-- A matrix bilinear form on the diagonal is its usual quadratic contraction. -/
private lemma matrixToBilin_self {ι : Type u} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (Z : ι → ℝ) :
    Matrix.toBilin' M Z Z = ∑ i, ∑ j, M i j * Z i * Z j := by
  -- Expand the bilinear form and commute the three scalar factors entrywise.
  rw [Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- On scalar histories, matrix contraction agrees with `quadraticStorage`. -/
private lemma matrixQuadratic_eq_storage {ℓ : ℕ}
    (M : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (Z : (Fin (ℓ + 1) × Fin 2) → ℝ) :
    (∑ i, ∑ j, M i j * Z i * Z j) = quadraticStorage M Z := by
  -- Scalar inner products are ordinary products, up to commutation of factors.
  rw [quadraticStorage_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp
  ring

/-- The lower-bound test matrix, including all directed origin/generated interpolation gaps. -/
def lowerMatrix {ℓ : ℕ} (γ ζ : ℝ)
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (μ : Block → Option (Fin ℓ) → Option (Fin ℓ) → NNReal) :
    Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ :=
  P - (∑ b : Block, ∑ i : Option (Fin ℓ), ∑ j : Option (Fin ℓ),
    (μ b i j : ℝ) • gapMatrix γ b i j) - ζ • currentMatrix

/-- Evaluation of the lower-bound matrix on a scalar storage history. -/
theorem lowerMatrix_quadratic {ℓ : ℕ} (γ ζ : ℝ)
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (μ : Block → Option (Fin ℓ) → Option (Fin ℓ) → NNReal)
    (Z : (Fin (ℓ + 1) × Fin 2) → ℝ) :
    (∑ a, ∑ d, lowerMatrix γ ζ P μ a d * Z a * Z d) =
      quadraticStorage P Z -
        (∑ b : Block, ∑ i : Option (Fin ℓ), ∑ j : Option (Fin ℓ),
          (μ b i j : ℝ) *
            (-interpolationNormal γ b j Z *
              (interpolationPosition b i Z - interpolationPosition b j Z))) -
        ζ * (Z (0, 0) ^ 2 + Z (0, 1) ^ 2) := by
  -- Evaluate the matrix expression through the bilinear map, which preserves its linear structure.
  rw [← matrixToBilin_self]
  rw [lowerMatrix]
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [matrixToBilin_self, matrixQuadratic_eq_storage]
  simp_rw [matrixToBilin_self, gapMatrix_quadratic]
  rw [currentMatrix_quadratic]

/-- The descent matrix is the canonical matrix of the descent quadratic form. -/
private lemma descentMatrix_eq_toMatrix' {ℓ : ℕ} (γ ω ε : ℝ)
    (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ) :
    descentMatrix γ ω ε lagMinus lagPlus P =
      (descentQuadraticForm γ ω ε lagMinus lagPlus P).toMatrix' := by
  -- Identify the defining scalar function with the quadratic-form interface.
  have descent_function : descentExpression γ ω ε lagMinus lagPlus P =
      fun X ↦ descentQuadraticForm γ ω ε lagMinus lagPlus P X := by
    funext X
    symm
    exact descentQuadraticForm_apply γ ω ε lagMinus lagPlus P X
  rw [descentMatrix, descent_function, Matrix.ofQuadraticEvaluation_eq_toMatrix']

/-- A finitely supported quadratic contraction is the corresponding finite double sum. -/
private lemma finsuppMatrixQuadratic_eq {ι : Type u} [Fintype ι]
    (M : Matrix ι ι ℝ) (x : ι →₀ ℝ) :
    x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) =
      ∑ i, ∑ j, M i j * x i * x j := by
  -- On a finite index type both finitely supported sums may be taken over `univ`.
  classical
  simp only [star_trivial]
  rw [Finsupp.sum_fintype]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finsupp.sum_fintype]
    · apply Finset.sum_congr rfl
      intro j hj
      ring
    · intro j
      ring
  · intro i
    simp

/-- Scalar quadratic storage is linear in its matrix argument. -/
protected theorem Internal.quadraticStorage_affine {ℓ : ℕ} (a b : ℝ)
    (P Q : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (Z : (Fin (ℓ + 1) × Fin 2) → ℝ) :
    quadraticStorage (a • P + b • Q) Z =
      a * quadraticStorage P Z +
        b * quadraticStorage Q Z := by
  -- Distribute each entry and then split both finite sums.
  rw [quadraticStorage_apply,
    quadraticStorage_apply,
    quadraticStorage_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    (∑ i, ∑ j, (a * P i j + b * Q i j) * inner ℝ (Z i) (Z j)) =
        ∑ i, ∑ j,
          (a * (P i j * inner ℝ (Z i) (Z j)) +
            b * (Q i j * inner ℝ (Z i) (Z j))) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ i, ((a * ∑ j, P i j * inner ℝ (Z i) (Z j)) +
          (b * ∑ j, Q i j * inner ℝ (Z i) (Z j))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = a * (∑ i, ∑ j, P i j * inner ℝ (Z i) (Z j)) +
        b * (∑ i, ∑ j, Q i j * inner ℝ (Z i) (Z j)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- Graph normals are affine in the scalar parameter. -/
protected theorem Internal.graphNormal_affine {ℓ : ℕ} (a b gamma lower upper : ℝ)
    (coefficient_sum : a + b = 1) (gamma_eq : gamma = a * lower + b * upper)
    (block : Block) (Z : (Fin (ℓ + 2) × Fin 2) → ℝ) (j : Fin (ℓ + 1)) :
    graphNormal gamma block Z j =
      a * graphNormal lower block Z j +
        b * graphNormal upper block Z j := by
  -- The two block formulas are linear in `gamma`; constant coordinate terms use `a + b = 1`.
  cases block with
  | F =>
      simp only [graphNormal, smul_eq_mul]
      rw [gamma_eq]
      calc
        Z (j.succ, 0) - (a * lower + b * upper) * Z (j.succ, 1) -
            graphPosition .F Z j =
          (a + b) * Z (j.succ, 0) - (a * lower + b * upper) * Z (j.succ, 1) -
            (a + b) * graphPosition .F Z j := by
              rw [coefficient_sum]
              ring
        _ = a * (Z (j.succ, 0) - lower * Z (j.succ, 1) -
              graphPosition .F Z j) +
            b * (Z (j.succ, 0) - upper * Z (j.succ, 1) -
              graphPosition .F Z j) := by ring
  | J =>
      simp only [graphNormal, smul_eq_mul]
      rw [gamma_eq]
      calc
        (a * lower + b * upper) * Z (j.succ, 1) +
            residual Z j =
          (a * lower + b * upper) * Z (j.succ, 1) +
            (a + b) * residual Z j := by
              rw [coefficient_sum]
              ring
        _ = a * (lower * Z (j.succ, 1) + residual Z j) +
            b * (upper * Z (j.succ, 1) + residual Z j) := by ring

/-- The scalar supply is affine in the algorithmic parameter. -/
protected theorem Internal.supply_affine {ℓ : ℕ} (a b gamma lower upper omega epsilon : ℝ)
    (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (coefficient_sum : a + b = 1) (gamma_eq : gamma = a * lower + b * upper)
    (Z : (Fin (ℓ + 2) × Fin 2) → ℝ) :
    supply gamma omega epsilon lagMinus lagPlus Z =
      a * supply lower omega epsilon lagMinus lagPlus Z +
        b * supply upper omega epsilon lagMinus lagPlus Z := by
  -- Rewrite every normal by its affine formula, distribute coefficients through both finite sums,
  -- and use `a + b = 1` for the residual term.
  have normalAffine (block : Block) (j : Fin (ℓ + 1)) :
      graphNormal gamma block Z j =
        a * graphNormal lower block Z j +
          b * graphNormal upper block Z j :=
    Internal.graphNormal_affine a b gamma lower upper coefficient_sum gamma_eq block Z j
  have residualAffine :
      epsilon * ‖residual Z 0‖ ^ 2 =
        a * (epsilon * ‖residual Z 0‖ ^ 2) +
          b * (epsilon * ‖residual Z 0‖ ^ 2) := by
    calc
      epsilon * ‖residual Z 0‖ ^ 2 =
          (a + b) * (epsilon * ‖residual Z 0‖ ^ 2) := by
            rw [coefficient_sum]
            ring
      _ = a * (epsilon * ‖residual Z 0‖ ^ 2) +
          b * (epsilon * ‖residual Z 0‖ ^ 2) := by ring
  have lagAffine :
      (∑ block : Block, ∑ d : Fin ℓ,
        ((lagMinus block d : ℝ) *
            inner ℝ (graphNormal gamma block Z 0)
              (graphPosition block Z 0 -
                graphPosition block Z d.succ) +
          (lagPlus block d : ℝ) *
            inner ℝ (graphNormal gamma block Z d.succ)
              (graphPosition block Z d.succ -
                graphPosition block Z 0))) =
        a * (∑ block : Block, ∑ d : Fin ℓ,
          ((lagMinus block d : ℝ) *
              inner ℝ (graphNormal lower block Z 0)
                (graphPosition block Z 0 -
                  graphPosition block Z d.succ) +
            (lagPlus block d : ℝ) *
              inner ℝ (graphNormal lower block Z d.succ)
                (graphPosition block Z d.succ -
                  graphPosition block Z 0))) +
        b * (∑ block : Block, ∑ d : Fin ℓ,
          ((lagMinus block d : ℝ) *
              inner ℝ (graphNormal upper block Z 0)
                (graphPosition block Z 0 -
                  graphPosition block Z d.succ) +
            (lagPlus block d : ℝ) *
              inner ℝ (graphNormal upper block Z d.succ)
                (graphPosition block Z d.succ -
                  graphPosition block Z 0))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro block hblock
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [normalAffine block 0, normalAffine block d.succ]
    simp only [Real.inner_apply]
    ring
  rw [supply_apply, supply_apply,
    supply_apply]
  rw [normalAffine .F 0, normalAffine .J 0, lagAffine]
  simp only [Real.inner_apply]
  linear_combination residualAffine

/-- Interpolation normals are affine in the scalar parameter. -/
protected theorem Internal.interpolationNormal_affine {ℓ : ℕ} (a b gamma lower upper : ℝ)
    (coefficient_sum : a + b = 1) (gamma_eq : gamma = a * lower + b * upper)
    (block : Block) (i : Option (Fin ℓ)) (Z : (Fin (ℓ + 1) × Fin 2) → ℝ) :
    interpolationNormal gamma block i Z =
      a * interpolationNormal lower block i Z +
        b * interpolationNormal upper block i Z := by
  -- The origin is zero; generated points use the same affine normal calculation as graph points.
  cases i with
  | none =>
      simp [interpolationNormal]
  | some j =>
      cases block with
      | F =>
          simp only [interpolationNormal]
          rw [gamma_eq]
          calc
            Z (j.succ, 0) - (a * lower + b * upper) * Z (j.succ, 1) -
                interpolationPosition .F (some j) Z =
              (a + b) * Z (j.succ, 0) -
                  (a * lower + b * upper) * Z (j.succ, 1) -
                (a + b) * interpolationPosition .F (some j) Z := by
                  rw [coefficient_sum]
                  ring
            _ = a * (Z (j.succ, 0) - lower * Z (j.succ, 1) -
                  interpolationPosition .F (some j) Z) +
                b * (Z (j.succ, 0) - upper * Z (j.succ, 1) -
                  interpolationPosition .F (some j) Z) := by ring
      | J =>
          simp only [interpolationNormal]
          rw [gamma_eq]
          calc
            (a * lower + b * upper) * Z (j.succ, 1) + Z (j.castSucc, 1) -
                Z (j.succ, 1) =
              (a * lower + b * upper) * Z (j.succ, 1) +
                (a + b) * (Z (j.castSucc, 1) - Z (j.succ, 1)) := by
                  rw [coefficient_sum]
                  ring
            _ = a * (lower * Z (j.succ, 1) + Z (j.castSucc, 1) - Z (j.succ, 1)) +
                b * (upper * Z (j.succ, 1) + Z (j.castSucc, 1) - Z (j.succ, 1)) := by
                  ring

/-- Every directed gap matrix is affine in the scalar parameter. -/
private lemma gapMatrix_affine {ℓ : ℕ} (a b gamma lower upper : ℝ)
    (coefficient_sum : a + b = 1) (gamma_eq : gamma = a * lower + b * upper)
    (block : Block) (i j : Option (Fin ℓ)) :
    gapMatrix gamma block i j =
      a • gapMatrix lower block i j +
        b • gapMatrix upper block i j := by
  -- Rewrite the normal in the scalar gap expression, then use polarization linearity.
  rw [gapMatrix, gapMatrix,
    gapMatrix]
  have expression_eq :
      (fun Z ↦ -interpolationNormal gamma block j Z *
        (interpolationPosition block i Z -
          interpolationPosition block j Z)) =
      fun Z ↦
        a * (-interpolationNormal lower block j Z *
          (interpolationPosition block i Z -
            interpolationPosition block j Z)) +
        b * (-interpolationNormal upper block j Z *
          (interpolationPosition block i Z -
            interpolationPosition block j Z)) := by
    funext Z
    rw [Internal.interpolationNormal_affine a b gamma lower upper coefficient_sum gamma_eq]
    ring
  rw [expression_eq, Matrix.ofQuadraticEvaluation_linearCombination]

/-- The weighted sum of all directed gaps is affine in the scalar parameter. -/
protected theorem Internal.gapSum_affine {ℓ : ℕ} (a b gamma lower upper : ℝ)
    (coefficient_sum : a + b = 1) (gamma_eq : gamma = a * lower + b * upper)
    (mu : Block → Option (Fin ℓ) → Option (Fin ℓ) → NNReal) :
    (∑ block : Block, ∑ i : Option (Fin ℓ), ∑ j : Option (Fin ℓ),
      (mu block i j : ℝ) • gapMatrix gamma block i j) =
      a • (∑ block : Block, ∑ i : Option (Fin ℓ), ∑ j : Option (Fin ℓ),
        (mu block i j : ℝ) • gapMatrix lower block i j) +
      b • (∑ block : Block, ∑ i : Option (Fin ℓ), ∑ j : Option (Fin ℓ),
        (mu block i j : ℝ) • gapMatrix upper block i j) := by
  -- Compare entries, expand the affine gap identity, and distribute through the three sums.
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro block hblock
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have gapEntry := congrFun
    (congrFun (gapMatrix_affine a b gamma lower upper coefficient_sum gamma_eq block i j) p) q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at gapEntry
  rw [gapEntry]
  ring

/-- The descent matrix is jointly affine in the parameter and storage matrix with fixed
supply weights, for arbitrary real coefficients summing to one. -/
theorem descentMatrix_affine {ℓ : ℕ} (a b gamma lower upper omega epsilon : ℝ)
    (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (P Q : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (hab : a + b = 1) (hgamma : gamma = a * lower + b * upper) :
    descentMatrix gamma omega epsilon lagMinus lagPlus (a • P + b • Q) =
      a • descentMatrix lower omega epsilon lagMinus lagPlus P +
        b • descentMatrix upper omega epsilon lagMinus lagPlus Q := by
  have hexpr : descentExpression gamma omega epsilon lagMinus lagPlus (a • P + b • Q) =
      fun Z ↦ a * descentExpression lower omega epsilon lagMinus lagPlus P Z +
        b * descentExpression upper omega epsilon lagMinus lagPlus Q Z := by
    funext Z
    simp only [descentExpression_apply]
    rw [Internal.quadraticStorage_affine, Internal.quadraticStorage_affine,
      Internal.supply_affine a b gamma lower upper omega epsilon lagMinus lagPlus hab hgamma]
    ring
  unfold descentMatrix
  rw [hexpr, Matrix.ofQuadraticEvaluation_linearCombination]

/-- The lower test matrix is jointly affine in the parameter and storage matrix with fixed
directed-gap weights and margin, for arbitrary real coefficients summing to one. -/
theorem lowerMatrix_affine {ℓ : ℕ} (a b gamma lower upper zeta : ℝ)
    (P Q : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (mu : Block → Option (Fin ℓ) → Option (Fin ℓ) → NNReal)
    (hab : a + b = 1) (hgamma : gamma = a * lower + b * upper) :
    lowerMatrix gamma zeta (a • P + b • Q) mu =
      a • lowerMatrix lower zeta P mu + b • lowerMatrix upper zeta Q mu := by
  unfold lowerMatrix
  rw [Internal.gapSum_affine a b gamma lower upper hab hgamma mu]
  ext p q
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (zeta * currentMatrix p q) * hab

/-- An explicit finite-memory ADMM certificate with its two finite PSD tests.
The separate lower test is essential because the stored objective coefficients may be signed. -/
structure Certificate (ℓ : ℕ) (γ : ℝ) where
  lagMinus : Block → Fin ℓ → NNReal
  lagPlus : Block → Fin ℓ → NNReal
  omega : ℝ
  epsilon : ℝ
  zeta : ℝ
  P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ
  μ : Block → Option (Fin ℓ) → Option (Fin ℓ) → NNReal
  memory_pos : 0 < ℓ
  gamma_pos : 0 < γ
  omega_pos : 0 < omega
  epsilon_pos : 0 < epsilon
  zeta_pos : 0 < zeta
  P_symm : P.IsSymm
  μ_diag : ∀ b i, μ b i i = 0
  value_balance : ∀ b j,
    (∑ i : Option (Fin ℓ), (μ b (some j) i : ℝ)) -
      (∑ i : Option (Fin ℓ), (μ b i (some j) : ℝ)) =
        lagCoefficient lagMinus lagPlus b j
  descent_psd : (descentMatrix γ omega epsilon lagMinus lagPlus P).PosSemidef
  lower_psd : (lowerMatrix γ zeta P μ).PosSemidef

namespace Certificate

/-- Construct a certificate from its concrete weights, matrices, multipliers, and test proofs. -/
def ofTests {ℓ : ℕ} {γ : ℝ} (lagMinus lagPlus : Block → Fin ℓ → NNReal)
    (omega epsilon zeta : ℝ)
    (P : Matrix (Fin (ℓ + 1) × Fin 2) (Fin (ℓ + 1) × Fin 2) ℝ)
    (μ : Block → Option (Fin ℓ) → Option (Fin ℓ) → NNReal)
    (memory_pos : 0 < ℓ) (gamma_pos : 0 < γ)
    (omega_pos : 0 < omega) (epsilon_pos : 0 < epsilon) (zeta_pos : 0 < zeta)
    (P_symm : P.IsSymm) (μ_diag : ∀ b i, μ b i i = 0)
    (value_balance : ∀ b j,
      (∑ i : Option (Fin ℓ), (μ b (some j) i : ℝ)) -
        (∑ i : Option (Fin ℓ), (μ b i (some j) : ℝ)) =
          lagCoefficient lagMinus lagPlus b j)
    (descent_psd : (descentMatrix γ omega epsilon lagMinus lagPlus P).PosSemidef)
    (lower_psd : (lowerMatrix γ zeta P μ).PosSemidef) : Certificate ℓ γ :=
  { lagMinus := lagMinus, lagPlus := lagPlus, omega := omega, epsilon := epsilon,
    zeta := zeta, P := P, μ := μ, memory_pos := memory_pos, gamma_pos := gamma_pos,
    omega_pos := omega_pos, epsilon_pos := epsilon_pos, zeta_pos := zeta_pos,
    P_symm := P_symm, μ_diag := μ_diag, value_balance := value_balance,
    descent_psd := descent_psd, lower_psd := lower_psd }

/-- The descent PSD test is equivalent to the universal scalar-history inequality. -/
theorem descent_iff {ℓ : ℕ} {γ : ℝ} (c : Certificate ℓ γ) :
    (descentMatrix γ c.omega c.epsilon c.lagMinus c.lagPlus c.P).PosSemidef ↔
      ∀ Z : (Fin (ℓ + 2) × Fin 2) → ℝ,
        0 ≤ quadraticStorage c.P (fun i ↦ Z (i.1.succ, i.2)) -
          quadraticStorage c.P (fun i ↦ Z (i.1.castSucc, i.2)) -
            supply γ c.omega c.epsilon c.lagMinus c.lagPlus Z := by
  -- Convert the PSD inequality from finitely supported vectors to finite functions.
  constructor
  · intro h Z
    have hZ := h.2 (Finsupp.equivFunOnFinite.symm Z)
    rw [finsuppMatrixQuadratic_eq, descentMatrix_quadratic] at hZ
    rw [Finsupp.coe_equivFunOnFinite_symm] at hZ
    simpa only [descentExpression_apply] using hZ
  · intro h
    constructor
    · -- Symmetry of the canonical quadratic-form matrix gives Hermitianity over `ℝ`.
      rw [descentMatrix_eq_toMatrix', Matrix.isHermitian_iff_isSymm]
      exact QuadraticForm.isSymm_toMatrix' _
    · intro x
      rw [finsuppMatrixQuadratic_eq, descentMatrix_quadratic]
      simpa only [descentExpression_apply] using h (fun i ↦ x i)

/-- The value-balance identity and lower PSD condition constituting the second finite test. -/
theorem lower_spec {ℓ : ℕ} {γ : ℝ} (c : Certificate ℓ γ) :
    (∀ b j,
      (∑ i : Option (Fin ℓ), (c.μ b (some j) i : ℝ)) -
        (∑ i : Option (Fin ℓ), (c.μ b i (some j) : ℝ)) =
          lagCoefficient c.lagMinus c.lagPlus b j) ∧
      (lowerMatrix γ c.zeta c.P c.μ).PosSemidef := by
  -- The two requested finite tests are stored verbatim in the certificate.
  exact ⟨c.value_balance, c.lower_psd⟩

/-- Common weights at two arbitrary real endpoints give a certificate at every
parameter of the closed interval. Only the storage matrix is interpolated. -/
noncomputable def interpolate {ℓ : ℕ} {gammaMinus gammaPlus gamma : ℝ}
    (cMinus : Certificate ℓ gammaMinus) (cPlus : Certificate ℓ gammaPlus)
    (hEndpoints : gammaMinus < gammaPlus) (hLower : gammaMinus ≤ gamma)
    (hUpper : gamma ≤ gammaPlus)
    (hLagMinus : cMinus.lagMinus = cPlus.lagMinus)
    (hLagPlus : cMinus.lagPlus = cPlus.lagPlus)
    (hOmega : cMinus.omega = cPlus.omega)
    (hEpsilon : cMinus.epsilon = cPlus.epsilon)
    (hZeta : cMinus.zeta = cPlus.zeta) (hMu : cMinus.μ = cPlus.μ) :
    Certificate ℓ gamma := by
  let theta : ℝ := (gamma - gammaMinus) / (gammaPlus - gammaMinus)
  have hgap : 0 < gammaPlus - gammaMinus := sub_pos.mpr hEndpoints
  have htheta : 0 ≤ theta := div_nonneg (sub_nonneg.mpr hLower) hgap.le
  have hthetaOne : theta ≤ 1 := (div_le_one hgap).2 (by linarith)
  have hone : 0 ≤ 1 - theta := sub_nonneg.mpr hthetaOne
  have hsum : (1 - theta) + theta = 1 := by ring
  have hgamma : gamma = (1 - theta) * gammaMinus + theta * gammaPlus := by
    dsimp only [theta]
    field_simp [hgap.ne']
    ring
  refine {
    lagMinus := cMinus.lagMinus
    lagPlus := cMinus.lagPlus
    omega := cMinus.omega
    epsilon := cMinus.epsilon
    zeta := cMinus.zeta
    P := (1 - theta) • cMinus.P + theta • cPlus.P
    μ := cMinus.μ
    memory_pos := cMinus.memory_pos
    gamma_pos := cMinus.gamma_pos.trans_le hLower
    omega_pos := cMinus.omega_pos
    epsilon_pos := cMinus.epsilon_pos
    zeta_pos := cMinus.zeta_pos
    P_symm := ?_
    μ_diag := cMinus.μ_diag
    value_balance := cMinus.value_balance
    descent_psd := ?_
    lower_psd := ?_ }
  · ext i j
    have hm := cMinus.P_symm.apply i j
    have hp := cPlus.P_symm.apply i j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply] at hm hp ⊢
    rw [hm, hp]
  · rw [descentMatrix_affine _ _ _ _ _ _ _ _ _ _ _ hsum hgamma]
    refine Matrix.PosSemidef.nonneg_smul_add _ _ _ _ cMinus.descent_psd ?_ hone htheta
    simpa only [← hLagMinus, ← hLagPlus, ← hOmega, ← hEpsilon] using cPlus.descent_psd
  · rw [lowerMatrix_affine _ _ _ _ _ _ _ _ _ hsum hgamma]
    refine Matrix.PosSemidef.nonneg_smul_add _ _ _ _ cMinus.lower_psd ?_ hone htheta
    simpa only [← hZeta, ← hMu] using cPlus.lower_psd

end Certificate

end

end ADMM.FiniteMemory
