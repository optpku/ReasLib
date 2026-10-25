import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_35
import ReasLib.Analysis.Convex.Conjugate.NegativeEntropy

open Matrix
open scoped BigOperators

noncomputable section

#check (negative_entropy_on_stdSimplex : (n : ℕ) → (Fin n → ℝ) → EReal)

#check (negative_entropy_on_stdSimplex_of_mem : ∀ {n : ℕ} {x : Fin n → ℝ},
    x ∈ stdSimplex ℝ (Fin n) →
      negative_entropy_on_stdSimplex n x = ((∑ i, x i * Real.log (x i) : ℝ) : EReal))

#check (negative_entropy_on_stdSimplex_of_not_mem : ∀ {n : ℕ} {x : Fin n → ℝ},
    x ∉ stdSimplex ℝ (Fin n) → negative_entropy_on_stdSimplex n x = ⊤)

#check (negative_entropy_fenchel_objective : ∀ {n : ℕ}, (Fin n → ℝ) → (Fin n → ℝ) → ℝ)

#check (negative_entropy_fenchel_objective_eq_neg_entropy_linear_objective :
    ∀ {n : ℕ} (y x : Fin n → ℝ),
      negative_entropy_fenchel_objective y x = -entropy_linear_objective y x)

#check (negative_entropy_on_stdSimplex_conjugate_eq_sSup : ∀ {n : ℕ} (y : Fin n → ℝ),
    conjugate_function (negative_entropy_on_stdSimplex n) (dotProductEquiv ℝ (Fin n) y) =
      sSup
        ((fun x : Fin n → ℝ ↦ ((negative_entropy_fenchel_objective y x : ℝ) : EReal)) ''
          stdSimplex ℝ (Fin n)))

#check (softmax_point_isMaxOn_negative_entropy_fenchel_objective :
    ∀ {n : ℕ} (y : Fin n → ℝ),
      IsMaxOn (negative_entropy_fenchel_objective y) (stdSimplex ℝ (Fin n)) (softmax_point y))

#check (negative_entropy_fenchel_objective_softmax_eq_log_sum_exp : ∀ {n : ℕ} (y : Fin n → ℝ),
    negative_entropy_fenchel_objective y (softmax_point y) = Real.log (∑ j, Real.exp (y j)))

/- Proposition 4.16: in nonzero dimension, the Fenchel conjugate of negative entropy on the
standard simplex is the log-sum-exp function. -/
#check (negative_entropy_on_stdSimplex_conjugate_eq_log_sum_exp :
    ∀ {n : ℕ} [NeZero n] (y : Fin n → ℝ),
      conjugate_function (negative_entropy_on_stdSimplex n) (dotProductEquiv ℝ (Fin n) y) =
        ((Real.log (∑ j, Real.exp (y j)) : ℝ) : EReal))
