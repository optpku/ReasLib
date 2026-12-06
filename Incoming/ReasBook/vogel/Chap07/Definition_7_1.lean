/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.UPRE

/-!
# Predictive risk and UPRE

The chapter uses normalized squared predictive error, matrix reconstruction, and the
signed residual to define the UPRE objective and characterize its global minimizers.
-/

universe u v w

/- The predictive risk is the normalized squared Euclidean norm of a predictive error vector. -/
#check (_root_.predictiveRisk :
  ∀ {n : Type u} [Fintype n], EuclideanSpace ℝ n → ℝ)

/- The defining formula for `predictiveRisk`. -/
#check (_root_.predictiveRisk_def :
  ∀ {n : Type u} [Fintype n] (p : EuclideanSpace ℝ n),
    predictiveRisk p = ‖p‖ ^ 2 / (Fintype.card n : ℝ))

/- Scaling a discrete vector scales its predictive risk by the square of that factor. -/
#check (_root_.predictiveRisk_smul :
  ∀ {n : Type u} [Fintype n] (s : ℝ) (p : EuclideanSpace ℝ n),
    predictiveRisk (s • p) = s ^ 2 * predictiveRisk p)

/- The regularized solution obtained by applying the regularization matrix to the data vector. -/
#check (_root_.regularizedSolution :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] {m : Type v} [Fintype m] [DecidableEq m],
    Matrix m n ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ m)

/- The defining formula for `regularizedSolution`. -/
#check (_root_.regularizedSolution_eq :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] {m : Type v} [Fintype m] [DecidableEq m]
    (R : Matrix m n ℝ) (d : EuclideanSpace ℝ n),
    regularizedSolution R d = R.toEuclideanLin d)

/- The influence matrix associated to a forward matrix and a regularization matrix. -/
#check (_root_.influenceMatrix :
  ∀ {n : Type u} {m : Type v} [Fintype m], Matrix n m ℝ → Matrix m n ℝ → Matrix n n ℝ)

/- The defining formula for `influenceMatrix`. -/
#check (_root_.influenceMatrix_def :
  ∀ {n : Type u} {m : Type v} [Fintype m] (K : Matrix n m ℝ) (R : Matrix m n ℝ),
    influenceMatrix K R = K * R)

/- The regularized residual associated to an influence matrix and the data vector. -/
#check (_root_.regularizedResidual :
  ∀ {n : Type u} [Fintype n] [DecidableEq n],
    Matrix n n ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)

/- The defining formula for `regularizedResidual`. -/
#check (_root_.regularizedResidual_eq :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (d : EuclideanSpace ℝ n),
    regularizedResidual A d = (A - 1).toEuclideanLin d)

/- The fixed-influence-matrix UPRE value built from the regularized residual and trace term. -/
#check (_root_.UPRE.value :
  ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℝ → ℝ → EuclideanSpace ℝ n → ℝ)

/- The defining formula for `UPRE.value`. -/
#check (_root_.UPRE.value_def :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (σ : ℝ)
    (d : EuclideanSpace ℝ n),
    UPRE.value A σ d = predictiveRisk (regularizedResidual A d) +
      (2 * σ ^ 2 / (Fintype.card n : ℝ)) * Matrix.trace A - σ ^ 2)

/- vogel | Chap07.Definition_7_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Definition_7_1
Definition 7.1-extra-1 (1). The UPRE objective associated to a family of influence matrices. -/
#check (_root_.UPRE.objective :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] {τ : Type w},
    (τ → Matrix n n ℝ) → ℝ → EuclideanSpace ℝ n → τ → ℝ)

/- The defining formula for `UPRE.objective` in terms of `UPRE.value`. -/
#check (_root_.UPRE.objective_apply :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] {τ : Type w}
    (Afamily : τ → Matrix n n ℝ) (σ : ℝ) (d : EuclideanSpace ℝ n) (a : τ),
    UPRE.objective Afamily σ d a = UPRE.value (Afamily a) σ d)

/- Definition 7.1-extra-1 (2). A parameter is a UPRE parameter when it minimizes
`UPRE.objective` on `Set.univ`. -/
#check (_root_.UPRE.IsMinimizer :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] {τ : Type w},
    (τ → Matrix n n ℝ) → ℝ → EuclideanSpace ℝ n → τ → Prop)

/- The defining characterization of `UPRE.IsMinimizer`. -/
#check (_root_.UPRE.isMinimizer_iff :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] {τ : Type w}
    (Afamily : τ → Matrix n n ℝ) (σ : ℝ) (d : EuclideanSpace ℝ n) (a : τ),
    UPRE.IsMinimizer Afamily σ d a ↔ IsMinOn (UPRE.objective Afamily σ d) Set.univ a)

/- Rewriting `regularizedResidual` through the factorization `A = K * R`. -/
#check (_root_.regularizedResidual_influenceMatrix :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] {m : Type v} [Fintype m] [DecidableEq m]
    (K : Matrix n m ℝ) (R : Matrix m n ℝ) (d : EuclideanSpace ℝ n),
    regularizedResidual (influenceMatrix K R) d =
      K.toEuclideanLin (regularizedSolution R d) - d)
