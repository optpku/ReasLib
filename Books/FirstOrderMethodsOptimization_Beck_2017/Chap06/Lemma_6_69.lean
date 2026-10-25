import ReasLib.Analysis.Convex.QuadraticOverLinearSimplex
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_11
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_8
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.EuclideanL1Norm

open scoped BigOperators
open WithLp (toLp)

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

#check (l1SquareVariationalOptimizer : EuclideanSpace ℝ ι → ι → ℝ)

#check (l1SquareVariationalOptimizer_apply : ∀ (x : EuclideanSpace ℝ ι) (j : ι),
  l1SquareVariationalOptimizer x j =
    if x = 0 then (Fintype.card ι : ℝ)⁻¹ else |x j| / ‖x‖₁)

#check (quadratic_over_linear_ne_bot : ∀ (s t : ℝ), φ (s, t) ≠ ⊥)

#check (l1SquareVariationalOptimizer_mem_stdSimplex : ∀ (x : EuclideanSpace ℝ ι),
  l1SquareVariationalOptimizer x ∈ stdSimplex ℝ ι)

#check (sq_l1_norm_le_sum_quadratic_over_linear_of_mem_stdSimplex :
  ∀ (x : EuclideanSpace ℝ ι) (lam : ι → ℝ), lam ∈ stdSimplex ℝ ι →
    ((‖x‖₁ ^ (2 : ℕ) : ℝ) : EReal) ≤ ∑ j, φ (x j, lam j))

#check (sum_quadratic_over_linear_at_l1SquareVariationalOptimizer :
  ∀ (x : EuclideanSpace ℝ ι),
    ∑ j, φ (x j, l1SquareVariationalOptimizer x j) =
      ((‖x‖₁ ^ (2 : ℕ) : ℝ) : EReal))

#check (l1SquareVariationalOptimizer_isMinOn : ∀ (x : EuclideanSpace ℝ ι),
  IsMinOn (fun lam : ι → ℝ ↦ ∑ j, φ (x j, lam j))
    (stdSimplex ℝ ι) (l1SquareVariationalOptimizer x))

#check (l1SquareVariationalOptimizer_isMinOn : ∀ (x : EuclideanSpace ℝ ι),
  IsMinOn
    (fun lam : ι → ℝ ↦ separableSum (fun j : ι ↦ fun t ↦ φ (x j, t)) (toLp 2 lam))
    (stdSimplex ℝ ι) (l1SquareVariationalOptimizer x))

/- Lemma 6.69: the infimum over the standard simplex of the quadratic-over-linear coordinate sum
is the squared `ℓ¹` norm, including the zero vector and simplex boundary points. -/
#check (l1SquareVariationalObjective_sInf_eq_sq_l1_norm : ∀ (x : EuclideanSpace ℝ ι),
  sInf ((fun lam : ι → ℝ ↦ ∑ j, φ (x j, lam j)) '' (stdSimplex ℝ ι)) =
    ((‖x‖₁ ^ (2 : ℕ) : ℝ) : EReal))
