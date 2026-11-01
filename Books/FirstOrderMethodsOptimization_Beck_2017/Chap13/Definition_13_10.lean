import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Matrix.Mul
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_4
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2
import ReasLib.Optimization.Applications.PolytopeQuadratic

open Matrix

/- Definition 13.10 defines a quadratic program on `ℝ^n` with feasible set the convex hull
of finitely many points, objective `(1 / 2) xᵀ Q x + bᵀ x`, and an extended-real optimal
value. Positive-definiteness of `Q` is a hypothesis of later results, not of these definitions. -/

/- Definition 13.10: the feasible set `Ω = conv{a₁, …, a_l}`. -/
#check (polytope_quadratic_feasible_set :
  ∀ {n l : ℕ}, (Fin l → (Fin n → ℝ)) → Set (Fin n → ℝ))

/- Definition 13.10: the quadratic objective `f_q(x) = (1 / 2) xᵀ Q x + bᵀ x`. -/
#check (polytope_quadratic_objective :
  ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)

/- Definition 13.10: evaluating the quadratic objective gives its defining formula. -/
#check (polytope_quadratic_objective_apply :
  ∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ),
    polytope_quadratic_objective Q b x =
      (1 / 2 : ℝ) * dotProduct x (Q *ᵥ x) + dotProduct b x)

/- Definition 13.10: the quadratic program (13.32) restricts the quadratic objective to `Ω`. -/
#check (polytope_quadratic_problem :
  ∀ {n l : ℕ}, Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) →
    (Fin l → (Fin n → ℝ)) → (Fin n → ℝ) → EReal)

/- Definition 13.10: on `Ω`, the quadratic program agrees with `f_q`. -/
#check (polytope_quadratic_problem_of_mem :
  ∀ {n l : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (a : Fin l → (Fin n → ℝ)) {x : Fin n → ℝ},
    x ∈ polytope_quadratic_feasible_set a →
      polytope_quadratic_problem Q b a x = polytope_quadratic_objective Q b x)

/- Definition 13.10: outside `Ω`, the quadratic program takes the value `⊤`. -/
#check (polytope_quadratic_problem_of_not_mem :
  ∀ {n l : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (a : Fin l → (Fin n → ℝ)) {x : Fin n → ℝ},
    x ∉ polytope_quadratic_feasible_set a → polytope_quadratic_problem Q b a x = ⊤)

/- Definition 13.10: the optimal value `f_opt` of the finite-hull quadratic program. -/
#check (polytope_quadratic_optimal_value :
  ∀ {n l : ℕ}, Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) →
    (Fin l → (Fin n → ℝ)) → EReal)

/- Definition 13.10: the optimal value is the infimum of the constrained objective's range. -/
#check (polytope_quadratic_optimal_value_eq_sInf :
  ∀ {n l : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (a : Fin l → (Fin n → ℝ)),
    polytope_quadratic_optimal_value Q b a =
      sInf (Set.range (polytope_quadratic_problem Q b a)))
