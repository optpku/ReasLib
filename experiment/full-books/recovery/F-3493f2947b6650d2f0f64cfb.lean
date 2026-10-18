import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_11
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3493f2947b6650d2f0f64cfb




-- Declarations for this item will be appended below by the statement pipeline.


noncomputable section

-- Proof sketch: for real matrices, Hermitian means equality with the conjugate transpose, and the
-- conjugate transpose of a real matrix is its ordinary transpose.
/-  A real symmetric matrix in `𝕊[n]` has a Hermitian underlying matrix. -/

theorem recovered_0 {n : ℕ} (X : 𝕊[n]) :
    (X : Matrix (Fin n) (Fin n) ℝ).IsHermitian := by
  first
  | exact _root_.symmetricSubtype_isHermitian
  | exact _root_.symmetricSubtype_isHermitian (n := n) (X := X)
  | solve | apply _root_.symmetricSubtype_isHermitian <;> assumption

#print axioms recovered_0

theorem recovered_1 {n : ℕ} : Matrix.IsSymm (0 : Matrix (Fin n) (Fin n) ℝ) := by
  first
  | exact _root_.zero_matrix_isSymm
  | exact _root_.zero_matrix_isSymm (n := n)
  | solve | apply _root_.zero_matrix_isSymm <;> assumption

#print axioms recovered_1

noncomputable def recovered_2 {n : ℕ} (X : 𝕊[n]) : Fin n → ℝ :=
  (symmetricSubtype_isHermitian X).eigenvalues

-- Proof sketch: unfold `symmetricEigenvalues`; evaluation at `i` is definitionally the `i`-th
-- ordered Hermitian eigenvalue of the underlying real symmetric matrix.
/-  Evaluating `symmetricEigenvalues` returns the corresponding ordered Hermitian eigenvalue of the
underlying real symmetric matrix. -/

example : @recovered_2 = @_root_.symmetricEigenvalues := rfl
#print axioms recovered_2

theorem recovered_3 {n : ℕ} (X : 𝕊[n]) (i : Fin n) :
    symmetricEigenvalues X i = (symmetricSubtype_isHermitian X).eigenvalues i := by
  first
  | exact _root_.symmetricEigenvalues_apply
  | exact _root_.symmetricEigenvalues_apply (n := n) (X := X) (i := i)
  | solve | apply _root_.symmetricEigenvalues_apply <;> assumption

#print axioms recovered_3
namespace Function

section

/-  Definition 7.11: a proper extended-real-valued function on real symmetric `n × n` matrices is
spectral when it factors through the ordered eigenvalue map of a proper function on `ℝ^n`; any
such factor is an associated function. -/

abbrev IsSpectralFunction := @_root_.Function.IsSpectralFunction

theorem recovered_5 {n : ℕ} (g : 𝕊[n] → EReal) :
    IsSpectralFunction g ↔
      IsProperExtendedRealFunction g ∧
        ∃ f : (Fin n → ℝ) → EReal, IsProperExtendedRealFunction f ∧
          ∀ X : 𝕊[n], g X = f (symmetricEigenvalues X) := by
  first
  | exact _root_.Function.isSpectralFunction_iff_exists_associatedFunction
  | exact _root_.Function.isSpectralFunction_iff_exists_associatedFunction (n := n) (g := g)
  | solve | apply _root_.Function.isSpectralFunction_iff_exists_associatedFunction <;> assumption

#print axioms Function.recovered_5

instance {n : ℕ} : IsSpectralFunction (fun _ : 𝕊[n] ↦ (0 : EReal)) := by
  refine
    { toIsProperExtendedRealFunction := ?_
      associatedFunction_exists := ?_ }
  · refine
      { ne_bot := ?_
        effective_domain_nonempty := ?_ }
    · -- The constant zero function never takes the value `-∞`.
      intro X
      simp
    · -- The zero symmetric matrix is in the effective domain because the function value is finite.
      refine ⟨⟨0, zero_matrix_isSymm⟩, ?_⟩
      simp [effective_domain]
  · -- Choose the constant zero function on eigenvalue coordinates as the associated function.
    refine ⟨fun _ : Fin n → ℝ ↦ (0 : EReal), ?_, ?_⟩
    · refine
        { ne_bot := ?_
          effective_domain_nonempty := ?_ }
      · -- The associated function is also constant zero, so it never attains `-∞`.
        intro x
        simp
      · -- The zero vector witnesses a finite associated-function value.
        refine ⟨0, ?_⟩
        simp [effective_domain]
    · -- Composing the constant zero profile with `symmetricEigenvalues` is still the zero function.
      intro X
      simp

end

end Function


end


end Recovery_F_3493f2947b6650d2f0f64cfb
