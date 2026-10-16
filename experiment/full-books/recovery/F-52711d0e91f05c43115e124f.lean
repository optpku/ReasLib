import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_13
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_52711d0e91f05c43115e124f




-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators Matrix
open Matrix

noncomputable section

section

variable {n : ℕ}

local notation "𝕊" => symmetricMatrices n

/-  Definition 7.13: the Schatten `1`-norm on the symmetric matrix space `𝕊^n` is the sum of the
absolute values of the ordered eigenvalues of the matrix. -/

noncomputable def recovered_0 (X : 𝕊) : ℝ :=
  let hX := X.property.isHermitian
  ∑ i, |hX.eigenvalues i|

-- Proof sketch: unfold `symmetric_schatten_one_norm`; its defining `let` names the Hermitian
-- structure carried by `X`, after which the statement is the displayed finite sum of absolute
-- eigenvalues.
/-  The defining formula for `symmetric_schatten_one_norm` is the sum of the absolute values of the
ordered eigenvalues of the symmetric matrix. -/

example : @recovered_0 = @_root_.symmetric_schatten_one_norm := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (X : 𝕊) :
    symmetric_schatten_one_norm X = (let hX := X.property.isHermitian; ∑ i, |hX.eigenvalues i|) := by
  first
  | exact _root_.symmetric_schatten_one_norm_def
  | exact _root_.symmetric_schatten_one_norm_def (X := X)
  | solve | apply _root_.symmetric_schatten_one_norm_def <;> assumption

#print axioms recovered_1

-- Proof sketch: this is the defining formula with the auxiliary Hermitian structure written
-- directly as `X.property.isHermitian` instead of via the local `let`-binding.
/-  The Schatten `1`-norm of a symmetric matrix is the sum of the absolute values of the ordered
eigenvalues of its canonical Hermitian representative. -/

@[simp] theorem recovered_2 (X : 𝕊) :
    symmetric_schatten_one_norm X = ∑ i, |X.property.isHermitian.eigenvalues i| := by
  first
  | exact _root_.symmetric_schatten_one_norm_apply
  | exact _root_.symmetric_schatten_one_norm_apply (X := X)
  | solve | apply _root_.symmetric_schatten_one_norm_apply <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3 (X : 𝕊) :
    ‖X‖ₛ₁ = (let hX := X.property.isHermitian; ∑ i, |hX.eigenvalues i|) := by
  first
  | exact _root_.symmetric_schatten_one_norm_eq_sum_abs_eigenvalues
  | exact _root_.symmetric_schatten_one_norm_eq_sum_abs_eigenvalues (X := X)
  | solve | apply _root_.symmetric_schatten_one_norm_eq_sum_abs_eigenvalues <;> assumption

#print axioms recovered_3

theorem recovered_4 (X : 𝕊) :
    0 ≤ ‖X‖ₛ₁ := by
  first
  | exact _root_.symmetric_schatten_one_norm_nonneg
  | exact _root_.symmetric_schatten_one_norm_nonneg (X := X)
  | solve | apply _root_.symmetric_schatten_one_norm_nonneg <;> assumption

#print axioms recovered_4
end


end


end Recovery_F_52711d0e91f05c43115e124f
