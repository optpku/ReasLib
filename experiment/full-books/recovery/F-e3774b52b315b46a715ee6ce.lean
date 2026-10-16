import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_20
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e3774b52b315b46a715ee6ce




-- Declarations for this item will be appended below by the statement pipeline.

open Matrix WithLp
open scoped BigOperators Matrix Matrix.Norms.Frobenius

noncomputable section

section

variable {m n : ℕ}

/- Definition 7.20 is `source-facing`: it introduces the Schatten `p`-norm on real rectangular
matrices as the `ℓ^p` norm of the singular-value list. The `core/canonical` owner in mathlib is
the singular-value sequence `X.toEuclideanLin.singularValues`, and the finite-vector
`ℓ^p` structure is the canonical `WithLp p` norm on `Fin (min m n) → ℝ`. The special cases
`p = 1`, `p = 2`, and `p = ∞` are then recorded as atomic companion theorems. -/

/-  Definition 7.20: the Schatten `p`-norm of a real `m × n` matrix is the `ℓ^p` norm of its
finite singular-value vector. -/

noncomputable def recovered_0 (p : ENNReal) [Fact (1 ≤ p)]
    (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖toLp p (fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i)‖


-- Proof sketch: unfold `matrix_schatten_norm`; it is defined exactly as the `WithLp p` norm of
-- the finite singular-value vector obtained by restricting `X.toEuclideanLin.singularValues` to
-- `Fin (min m n)`.
/-  The defining formula for the matrix Schatten `p`-norm is the `WithLp p` norm of the singular
value vector. -/

example : @recovered_0 = @_root_.matrix_schatten_norm := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (p : ENNReal) [Fact (1 ≤ p)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    matrix_schatten_norm p X =
      ‖toLp p (fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i)‖ := by
  first
  | exact _root_.matrix_schatten_norm_def
  | exact _root_.matrix_schatten_norm_def (p := p) (X := X)
  | solve | apply _root_.matrix_schatten_norm_def <;> assumption

#print axioms recovered_1

theorem recovered_2 (p : ENNReal) [Fact (1 ≤ p)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrix_schatten_norm p X := by
  first
  | exact _root_.matrix_schatten_norm_nonneg
  | exact _root_.matrix_schatten_norm_nonneg (p := p) (X := X)
  | solve | apply _root_.matrix_schatten_norm_nonneg <;> assumption

#print axioms recovered_2

theorem recovered_3
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[(1 : ENNReal)] X =
      ∑ i : Fin (min m n), X.toEuclideanLin.singularValues i := by
  first
  | exact _root_.matrix_schatten_one_norm_eq_sum_singular_values
  | exact _root_.matrix_schatten_one_norm_eq_sum_singular_values (X := X)
  | solve | apply _root_.matrix_schatten_one_norm_eq_sum_singular_values <;> assumption

#print axioms recovered_3

lemma recovered_4 {k : ℕ} (hk : 0 < k) {f : Fin k → ℝ}
    (hf_mono : Antitone f) (hf_nonneg : ∀ i, 0 ≤ f i) :
    ‖toLp (⊤ : ENNReal) f‖ = f ⟨0, hk⟩ := by
  first
  | exact _root_.linfty_norm_eq_first_of_antitone_nonneg
  | exact _root_.linfty_norm_eq_first_of_antitone_nonneg (k := k) (hk := hk) (f := f) (hf_mono := hf_mono) (hf_nonneg := hf_nonneg)
  | solve | apply _root_.linfty_norm_eq_first_of_antitone_nonneg <;> assumption

#print axioms recovered_4

theorem recovered_5
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[⊤] X = X.toEuclideanLin.singularValues 0 := by
  first
  | exact _root_.matrix_schatten_top_norm_eq_first_singular_value
  | exact _root_.matrix_schatten_top_norm_eq_first_singular_value (X := X)
  | solve | apply _root_.matrix_schatten_top_norm_eq_first_singular_value <;> assumption

#print axioms recovered_5
section L2Operator

open scoped Matrix.Norms.L2Operator

/-  The Schatten `∞`-norm of a real matrix equals the Euclidean induced matrix operator norm. -/

theorem recovered_6
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[⊤] X = ‖X‖ := by
  first
  | exact _root_.matrix_schatten_top_norm_eq_l2_induced_matrix_norm
  | exact _root_.matrix_schatten_top_norm_eq_l2_induced_matrix_norm (X := X)
  | solve | apply _root_.matrix_schatten_top_norm_eq_l2_induced_matrix_norm <;> assumption

#print axioms recovered_6
end L2Operator

-- Proof sketch: specialize the defining `ℓ^p` formula to `p = 2` and apply `PiLp.norm_eq_of_L2`
-- to obtain the square-root-of-sum-of-squares expression.
/-  The Schatten `2`-norm of a real matrix is the Euclidean norm of its singular-value vector. -/

theorem recovered_7
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[(2 : ENNReal)] X =
      Real.sqrt (∑ i : Fin (min m n), X.toEuclideanLin.singularValues i ^ (2 : ℕ)) := by
  first
  | exact _root_.matrix_schatten_two_norm_eq_sqrt_sum_sq_singular_values
  | exact _root_.matrix_schatten_two_norm_eq_sqrt_sum_sq_singular_values (X := X)
  | solve | apply _root_.matrix_schatten_two_norm_eq_sqrt_sum_sq_singular_values <;> assumption

#print axioms recovered_7

lemma recovered_8
    (X : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i : Fin (min m n), X.toEuclideanLin.singularValues i ^ (2 : ℕ)) =
      Matrix.trace (Xᵀ * X) := by
  first
  | exact _root_.sum_sq_singular_values_eq_trace_transpose_mul
  | exact _root_.sum_sq_singular_values_eq_trace_transpose_mul (X := X)
  | solve | apply _root_.sum_sq_singular_values_eq_trace_transpose_mul <;> assumption

#print axioms recovered_8

theorem recovered_9
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[(2 : ENNReal)] X =
      Real.sqrt (Matrix.trace (Xᵀ * X)) := by
  first
  | exact _root_.matrix_schatten_two_norm_eq_sqrt_trace_transpose_mul
  | exact _root_.matrix_schatten_two_norm_eq_sqrt_trace_transpose_mul (X := X)
  | solve | apply _root_.matrix_schatten_two_norm_eq_sqrt_trace_transpose_mul <;> assumption

#print axioms recovered_9
end


end


end Recovery_F_e3774b52b315b46a715ee6ce
