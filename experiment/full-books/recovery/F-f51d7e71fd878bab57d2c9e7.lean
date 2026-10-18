import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_12
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f51d7e71fd878bab57d2c9e7





-- Declarations for this item will be appended below by the statement pipeline.

open scoped Matrix Matrix.Norms.Frobenius

noncomputable section

section

variable {m n : ℕ}

local notation "Mmn" => Matrix (Fin m) (Fin n) ℝ

/-
Definition 12.12 is `source-facing`: it fixes the two-dimensional total-variation denoising
objective on `ℝ^(m × n)` with a matrix-side total-variation regularizer `TV`.

Domain sampling against the nearby project owners gives:
- `source-facing`: the matrix denoising objective
  `x ↦ (1 / 2) ‖x - d‖_F^2 + λ TV(x)`;
- `core/canonical`: `denoising_problem_objective` from Definition 12.10, the chapter owner for
  quadratic-data-fidelity denoising models;
- `derived API`: `denoising_problem_objective_apply`, whose specialization gives the pointwise
  formula below.

Primitive data here are only the matrix datum `d`, the positive scalar parameter `λ : PosReal`,
and the regularizer `TV : Mmn → ℝ`. The public owner should therefore be the direct
specialization of the Chapter 12 denoising owner to the matrix space and identity map, with the
pointwise formula derived from that owner rather than from a parallel real-valued helper. -/

/-  Definition 12.12: the two-dimensional total variation denoising problem is the minimization
of the Chapter 12 denoising objective specialized to the matrix space, the identity map, and a
matrix-side regularizer. -/

abbrev recovered_0
    (TV : Mmn → ℝ) (d : Mmn) (lam : PosReal) : Mmn → EReal :=
  denoising_problem_objective d
    (fun x ↦ ↑((lam : ℝ) * TV x))
    id

/- The companion apply theorem follows the nearby Chapter 12 pattern from
`denoising_problem_objective_apply`. -/
/-  Evaluating the companion `EReal` denoising objective at `x` gives
`(1 / 2) ‖x - d‖_F^2 + λ TV(x)`. -/

example : @recovered_0 = @_root_.two_dimensional_total_variation_denoising_objective := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (TV : Mmn → ℝ) (d x : Mmn) (lam : PosReal) :
    two_dimensional_total_variation_denoising_objective TV d lam x =
      ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + ↑((lam : ℝ) * TV x) := by
  first
  | exact _root_.two_dimensional_total_variation_denoising_objective_apply
  | exact _root_.two_dimensional_total_variation_denoising_objective_apply (TV := TV) (d := d) (x := x) (lam := lam)
  | solve | apply _root_.two_dimensional_total_variation_denoising_objective_apply <;> assumption

#print axioms recovered_1
end


end


end Recovery_F_f51d7e71fd878bab57d2c9e7
