module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

@[expose] public section

noncomputable section

variable {m n p : ℕ}

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
  (D : Matrix (Fin p) (Fin n) ℝ) (lam : ℝ)

/-- The least-squares loss is half the squared Euclidean norm of the residual `A x - b`. -/
abbrev least_squares_loss : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ (2 : ℕ)

/-- The analysis `ℓ¹` penalty is the Euclidean-coordinate `ℓ¹` norm of `D x`. -/
abbrev analysis_l1_penalty : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ EuclideanSpace.l1Norm (D.toEuclideanLin x)

/-- The ambient `ℓ¹` regularizer is the Euclidean-coordinate `ℓ¹` norm scaled by `lam`. -/
abbrev ambient_l1_regularizer (n : ℕ) (lam : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ lam * EuclideanSpace.l1Norm x

/-- Evaluating the least-squares loss gives half the squared Euclidean residual norm. -/
@[simp] theorem least_squares_loss_apply (x : EuclideanSpace ℝ (Fin n)) :
    least_squares_loss A b x = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ (2 : ℕ) :=
  rfl

/-- Evaluating the analysis `ℓ¹` penalty gives the Euclidean-coordinate `ℓ¹` norm of `D x`. -/
@[simp] theorem analysis_l1_penalty_apply (x : EuclideanSpace ℝ (Fin n)) :
    analysis_l1_penalty D x = EuclideanSpace.l1Norm (D.toEuclideanLin x) :=
  rfl

/-- Evaluating the ambient `ℓ¹` regularizer gives `lam` times the Euclidean-coordinate `ℓ¹` norm. -/
@[simp] theorem ambient_l1_regularizer_apply (x : EuclideanSpace ℝ (Fin n)) :
    ambient_l1_regularizer n lam x = lam * EuclideanSpace.l1Norm x :=
  rfl
