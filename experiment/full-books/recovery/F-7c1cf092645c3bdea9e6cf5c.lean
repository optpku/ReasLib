import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7c1cf092645c3bdea9e6cf5c



-- Declarations for this item will be appended below by the statement pipeline.

open Matrix

noncomputable section

section

variable {n : ℕ}

local notation "𝕊" => selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)

/- Definition 7.10 is `source-facing`: the textbook introduces the ordered eigenvalue vector of a
real symmetric matrix. The canonical owner already available in the project is the symmetric-matrix
space `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`, and the ordered spectral data is
provided by mathlib's Hermitian eigenvalue enumeration `Matrix.IsHermitian.eigenvalues₀`. -/

/-  Definition 7.10: the eigenvalue function `λ : 𝕊^n → ℝ^n` sends a real symmetric matrix to its
eigenvalues listed in weakly decreasing order. -/

noncomputable def recovered_0 (X : 𝕊) : Fin n → ℝ :=
  fun i ↦ (X.property.isHermitian).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

-- Proof sketch: unfold `symmetric_eigenvalue_function`; its `i`-th coordinate is definitionally
-- the `i`-th entry of the ordered Hermitian spectrum of `X`, transported along the canonical
-- equality `Fintype.card (Fin n) = n`.
/-  The `i`-th coordinate of `symmetric_eigenvalue_function X` is the `i`-th ordered eigenvalue of
`X`. -/

example : @recovered_0 = @_root_.symmetric_eigenvalue_function := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (X : 𝕊) (i : Fin n) :
    symmetric_eigenvalue_function X i =
      (X.property.isHermitian).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  first
  | exact _root_.symmetric_eigenvalue_function_apply
  | solve | apply _root_.symmetric_eigenvalue_function_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 (X : 𝕊) :
    Antitone (symmetric_eigenvalue_function X) := by
  first
  | exact _root_.symmetric_eigenvalue_function_antitone
  | solve | apply _root_.symmetric_eigenvalue_function_antitone <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_7c1cf092645c3bdea9e6cf5c
