import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_18
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_af4679ebcb5ca6b88d828327





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

namespace Matrix

section

variable {m n : ℕ}

/- Definition 7.18 is `source-facing`: it defines spectral functions on real rectangular matrices
by factoring through the singular-value map. The `core/canonical` owner for the matrix spectral
data already present in the project is `singular_value_function`, built from
`LinearMap.singularValues` in Definition 7.15. -/

/-  Definition 7.18: a proper extended-real-valued function on `ℝ^(m × n)` is spectral when it
factors through the singular-value function via some proper extended-real-valued function on
`ℝ^(min m n)`; any such factor is an associated function. -/

abbrev IsSpectralFunction := @_root_.Matrix.IsSpectralFunction

theorem recovered_1
    (g : Matrix (Fin m) (Fin n) ℝ → EReal) :
    IsSpectralFunction g ↔
      IsProperExtendedRealFunction g ∧
        ∃ f : (Fin (min m n) → ℝ) → EReal,
          IsProperExtendedRealFunction f ∧ g = f ∘ singular_value_function := by
  first
  | exact _root_.Matrix.isSpectralFunction_iff_exists_associatedFunction
  | exact _root_.Matrix.isSpectralFunction_iff_exists_associatedFunction (g := g)
  | solve | apply _root_.Matrix.isSpectralFunction_iff_exists_associatedFunction <;> assumption

#print axioms Matrix.recovered_1
abbrev isSpectralFunction_iff_exists_associatedFunction := @Matrix.recovered_1

theorem recovered_2 :
    IsProperExtendedRealFunction (fun _ : Matrix (Fin m) (Fin n) ℝ ↦ (0 : EReal)) := by
  first
  | exact _root_.Matrix.matrix_const_zero_isProperExtendedRealFunction
  | solve | apply _root_.Matrix.matrix_const_zero_isProperExtendedRealFunction <;> assumption

#print axioms Matrix.recovered_2
abbrev matrix_const_zero_isProperExtendedRealFunction := @Matrix.recovered_2

theorem recovered_3 :
    IsProperExtendedRealFunction (fun _ : (Fin (min m n) → ℝ) ↦ (0 : EReal)) := by
  first
  | exact _root_.Matrix.singular_coordinate_const_zero_isProperExtendedRealFunction
  | solve | apply _root_.Matrix.singular_coordinate_const_zero_isProperExtendedRealFunction <;> assumption

#print axioms Matrix.recovered_3
abbrev singular_coordinate_const_zero_isProperExtendedRealFunction := @Matrix.recovered_3

theorem recovered_4 :
    (fun _ : Matrix (Fin m) (Fin n) ℝ ↦ (0 : EReal)) =
      (fun _ : (Fin (min m n) → ℝ) ↦ (0 : EReal)) ∘ singular_value_function := by
  first
  | exact _root_.Matrix.matrix_const_zero_factorization_through_singular_value_function
  | solve | apply _root_.Matrix.matrix_const_zero_factorization_through_singular_value_function <;> assumption

#print axioms Matrix.recovered_4
abbrev matrix_const_zero_factorization_through_singular_value_function := @Matrix.recovered_4

instance : IsSpectralFunction (fun _ : Matrix (Fin m) (Fin n) ℝ ↦ (0 : EReal)) := by
  -- Choose the constant zero profile on singular-value coordinates as the associated function.
  refine
    { toIsProperExtendedRealFunction := matrix_const_zero_isProperExtendedRealFunction
      associatedFunction_exists := ?_ }
  exact
    ⟨fun _ : (Fin (min m n) → ℝ) ↦ (0 : EReal),
      singular_coordinate_const_zero_isProperExtendedRealFunction,
      matrix_const_zero_factorization_through_singular_value_function⟩

end

end Matrix


end


end Recovery_F_af4679ebcb5ca6b88d828327
