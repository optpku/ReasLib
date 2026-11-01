import FirstOrderMethodsOptimization_Beck_2017.Chap06.EuclideanL1Norm
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_55
import ReasLib.Optimization.Applications.LeastSquares

noncomputable section

section

variable {m n p : ℕ}

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
  (D : Matrix (Fin p) (Fin n) ℝ) (lam : ℝ)

#check (least_squares_loss A b : EuclideanSpace ℝ (Fin n) → ℝ)
#check (analysis_l1_penalty D : EuclideanSpace ℝ (Fin n) → ℝ)
#check (ambient_l1_regularizer n lam : EuclideanSpace ℝ (Fin n) → ℝ)

#check (least_squares_loss_apply A b :
  ∀ x : EuclideanSpace ℝ (Fin n),
    least_squares_loss A b x = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ (2 : ℕ))

#check (analysis_l1_penalty_apply D :
  ∀ x : EuclideanSpace ℝ (Fin n),
    analysis_l1_penalty D x = ‖D.toEuclideanLin x‖₁)

#check (ambient_l1_regularizer_apply (n := n) lam :
  ∀ x : EuclideanSpace ℝ (Fin n),
    ambient_l1_regularizer n lam x = lam * ‖x‖₁)

/- Definition 10.60: the least-squares analysis-`ℓ¹` objective is the sum of the half squared
residual norm, the analysis `ℓ¹` penalty, and the ambient `ℓ¹` regularizer. -/
#check (composite_model_objective_apply
    (composite_model_objective (least_squares_loss A b) (analysis_l1_penalty D))
    (ambient_l1_regularizer n lam) :
    ∀ x : EuclideanSpace ℝ (Fin n),
      H[least_squares_loss A b, analysis_l1_penalty D, ambient_l1_regularizer n lam] x =
        (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ (2 : ℕ) + ‖D.toEuclideanLin x‖₁ +
          lam * ‖x‖₁)

end
