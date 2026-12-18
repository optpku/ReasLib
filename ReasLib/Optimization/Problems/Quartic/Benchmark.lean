/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.QuarticBenchmark
public import ReasLib.Optimization.Problems.Quartic.Steps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Newton steps on the four-dimensional quartic benchmark
-/

@[expose] public section

noncomputable section

namespace QuarticBenchmark


open QuarticNewton
open Filter Topology

abbrev Point := EuclideanSpace ℝ (Fin 4)

def operator : Point →L[ℝ] Point := matrix.toEuclideanLin.toContinuousLinearMap

theorem quadratic_expanded (x : Point) :
    quadratic operator x =
      5*x 0^2+4*x 1^2+3*x 2^2+2*x 3^2+2*x 0*x 1+x 0*x 3+x 1*x 2 := by
  change quadraticForm x = _
  norm_num [quadraticForm, matrix, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
    Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]
  ring

theorem objective_expanded (σ : ℝ) (x : Point) : objective σ x =
    (x 0^2+x 1^2+x 2^2+x 3^2)/2 + σ/4 *
      (5*x 0^2+4*x 1^2+3*x 2^2+2*x 3^2+2*x 0*x 1+x 0*x 3+x 1*x 2)^2 := by
  rw [objective_apply,← quadratic_expanded,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]
  change _ + σ/4 * quadraticForm x ^ 2 = _ + σ/4 * quadraticForm x ^ 2
  ring

theorem quadratic_lower (x : Point) : ‖x‖^2 ≤ quadratic operator x := by
  rw [quadratic_expanded,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]
  linarith only [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3),
    sq_nonneg (x 0+x 1),sq_nonneg (x 0+x 3),sq_nonneg (x 1+x 2)]

theorem operator_positive : operator.IsPositive := by
  constructor
  · change matrix.toEuclideanLin.IsSymmetric
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply,real_inner_comm x (operator x)]
    exact (sq_nonneg _).trans (quadratic_lower x)

variable {σ : ℝ}

def fullStep (hσ : 0 ≤ σ) (x : Point) : Point :=
  Classical.choose (exists_unique operator_positive hσ x).exists

theorem fullStep_spec (hσ : 0 ≤ σ) (x : Point) :
    Full operator σ x (fullStep hσ x) :=
  Classical.choose_spec (exists_unique operator_positive hσ x).exists

def searchSize (hσ : 0 ≤ σ) (x : Point) : ℝ :=
  Classical.choose (line_exists operator hσ x (fullStep hσ x-x))

theorem searchSize_spec (hσ : 0 ≤ σ) (x : Point) :
    0 ≤ searchSize hσ x ∧ IsMinOn
      (fun t : ℝ => objective σ (x+t • (fullStep hσ x-x))) (Set.Ici 0) (searchSize hσ x) :=
  Classical.choose_spec (line_exists operator hσ x (fullStep hσ x-x))

def lineStep (hσ : 0 ≤ σ) (x : Point) : Point := x + searchSize hσ x • (fullStep hσ x-x)

theorem rate_of_steps (hσ : 0 ≤ σ) {v : ℕ → Point}
    (hv : ∀ k, v (k+1) = fullStep hσ (v k) ∨ v (k+1) = lineStep hσ (v k)) :
    (∀ k, objective σ (v k) ≤ (4/5)^k * objective σ (v 0)) ∧
    (∀ k, ‖v (k+1)‖ ≤ 2 * σ * ‖operator‖^2 * ‖v k‖^3) ∧ Tendsto v atTop (𝓝 0) := by
  apply rate operator_positive hσ
  intro k
  rcases hv k with he|he
  · rw [he]
    exact (fullStep_spec hσ _).accepted
  · rw [he]
    exact (fullStep_spec hσ _).line (searchSize_spec hσ _).2

theorem pure_lower (hσ : 0 ≤ σ) (x : Point) :
    2*σ*‖x‖^3 ≤ (1+3*σ*‖operator‖^2*‖x‖^2)*‖fullStep hσ x‖ :=
  (fullStep_spec hσ x).reverse operator_positive hσ quadratic_lower

end QuarticBenchmark
