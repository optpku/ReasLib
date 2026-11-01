import ReasLib.Optimization.Applications.Denoising
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_1

universe u v

noncomputable section

variable {E : Type u} {Y : Type v}
variable [NormedAddCommGroup E]

/- Definition 12.10: the quadratic denoising data-fidelity term. -/
#check (_root_.denoising_data_fidelity : E → E → EReal)

/- Definition 12.10: evaluation of the quadratic denoising data-fidelity term. -/
#check (_root_.denoising_data_fidelity_apply : ∀ (d x : E),
  denoising_data_fidelity d x = ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal))

/- Definition 12.10: the denoising objective with regularizer composed with the map `A`. -/
#check (_root_.denoising_problem_objective : E → (Y → EReal) → (E → Y) → E → EReal)

/- Definition 12.10: evaluation of the denoising objective. -/
#check (_root_.denoising_problem_objective_apply :
  ∀ (d : E) (R : Y → EReal) (A : E → Y) (x : E),
    denoising_problem_objective d R A x =
      ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + R (A x))

/- Definition 12.10: the optimal value of the denoising objective. -/
#check (_root_.denoising_problem_optimal_value : E → (Y → EReal) → (E → Y) → EReal)

/- Definition 12.10: the optimal value is the infimum of the attained objective values. -/
#check (_root_.denoising_problem_optimal_value_eq_sInf :
  ∀ (d : E) (R : Y → EReal) (A : E → Y),
    denoising_problem_optimal_value d R A =
      sInf (Set.range (denoising_problem_objective d R A)))
