import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Basic
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_44
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_8
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_10
import ReasLib.Optimization.Applications.TotalVariation

open scoped BigOperators

notation:max "D[" n "]" => one_dimensional_total_variation_difference_operator n

/- Textbook notation for the canonical Hilbert adjoint of the one-dimensional TV difference
operator. -/
set_option quotPrecheck false in
notation:max "Dᵀ[" n "]" =>
  (show EuclideanSpace ℝ (Fin (n - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) from
    (D[n]).adjoint)

#check (one_dimensional_total_variation_difference_matrix :
  (n : ℕ) → Matrix (Fin (n - 1)) (Fin n) ℝ)

/- Definition 12.19: the adjacent-difference matrix has coefficient 1 at the left endpoint,
coefficient -1 at the right endpoint, and coefficient 0 elsewhere. -/
#check (one_dimensional_total_variation_difference_matrix_apply :
  ∀ (n : ℕ) (i : Fin n) (j : Fin (n + 1)),
    one_dimensional_total_variation_difference_matrix (n + 1) i j =
      if j = i.castSucc then (1 : ℝ)
      else if j = i.succ then (-1 : ℝ)
      else 0)

#check (one_dimensional_total_variation_difference_operator :
  (n : ℕ) → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - 1)))

#check (one_dimensional_total_variation_difference_operator_eq :
  ∀ (n : ℕ), D[n] =
    (one_dimensional_total_variation_difference_matrix n).toEuclideanLin)

#check (one_dimensional_total_variation_difference_operator_adjoint_eq_transpose :
  ∀ (n : ℕ), Dᵀ[n] =
    (one_dimensional_total_variation_difference_matrix n).transpose.toEuclideanLin)

#check (one_dimensional_total_variation_difference_operator_apply :
  ∀ {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n),
    D[n + 1] x i = x i.castSucc - x i.succ)

#check (one_dimensional_total_variation_edge_left :
  ∀ {n : ℕ}, Fin (n - 1) → Fin n)

#check (one_dimensional_total_variation_edge_right :
  ∀ {n : ℕ}, Fin (n - 1) → Fin n)

#check (one_dimensional_total_variation_edge_left_val :
  ∀ {n : ℕ} (e : Fin (n - 1)),
    (one_dimensional_total_variation_edge_left e).1 = e.1)

#check (one_dimensional_total_variation_edge_right_val :
  ∀ {n : ℕ} (e : Fin (n - 1)),
    (one_dimensional_total_variation_edge_right e).1 = e.1 + 1)

#check (one_dimensional_total_variation_difference_operator_apply_edge :
  ∀ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (e : Fin (n - 1)),
    D[n] x e = x (one_dimensional_total_variation_edge_left e) -
      x (one_dimensional_total_variation_edge_right e))

#check (one_dimensional_total_variation :
  ∀ {n : ℕ}, EuclideanSpace ℝ (Fin n) → ℝ)

#check (one_dimensional_total_variation_def :
  ∀ {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))),
    one_dimensional_total_variation x = ∑ i : Fin n, |x i.castSucc - x i.succ|)

#check (one_dimensional_total_variation_denoising_objective :
  ∀ {n : ℕ}, EuclideanSpace ℝ (Fin n) → PosReal → EuclideanSpace ℝ (Fin n) → EReal)

#check (one_dimensional_total_variation_denoising_objective_apply :
  ∀ {n : ℕ} (d x : EuclideanSpace ℝ (Fin n)) (lam : PosReal),
    one_dimensional_total_variation_denoising_objective d lam x =
      ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) +
        (((lam : ℝ) * one_dimensional_total_variation x : ℝ) : EReal))
