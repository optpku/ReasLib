import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_65dcab3a4373f82ad6da4f20

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

open Matrix

noncomputable section

section

variable {n : ℕ}

local notation "𝕊" => symmetricMatrices n

/-  The ordered eigenvalue map on the symmetric matrix space `𝕊^n`, sending `X` to the decreasingly
ordered list of its real eigenvalues indexed by `Fin n`. -/

noncomputable def recovered_0 (X : 𝕊) : Fin n → ℝ :=
  (X.property.isHermitian).eigenvalues

-- Proof sketch: unfold `symmetricEigenvalues`; it is defined to be the canonical Hermitian
-- eigenvalue list attached to the underlying symmetric matrix.
/-  Evaluating `symmetricEigenvalues X` at `i` gives the `i`-th entry of the canonical decreasing
eigenvalue list of the symmetric matrix `X`. -/

example : @recovered_0 = @_root_.symmetricEigenvalues_7_23 := rfl
#print axioms recovered_0
noncomputable abbrev symmetricEigenvalues_7_23 := @recovered_0

theorem recovered_1 (X : 𝕊) (i : Fin n) :
    symmetricEigenvalues_7_23 X i = (X.property.isHermitian).eigenvalues i := by
  first
  | exact _root_.symmetricEigenvalues_7_23_apply
  | exact _root_.symmetricEigenvalues_7_23_apply (X := X) (i := i)
  | solve | apply _root_.symmetricEigenvalues_7_23_apply <;> assumption

#print axioms recovered_1


private theorem recovered_3 (x : Fin n → ℝ) :
    Matrix.diagonal (x↓) ∈ symmetricMatrices n := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.diagonal_mem_symmetricMatrices")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.diagonal_mem_symmetricMatrices") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.diagonal_mem_symmetricMatrices") <;> assumption

#print axioms recovered_3
abbrev diagonal_mem_symmetricMatrices := @recovered_3

private noncomputable def recovered_4 (x : Fin n → ℝ) : 𝕊 :=
  ⟨Matrix.diagonal (x↓), diagonal_mem_symmetricMatrices x⟩


example : @recovered_4 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.descendingDiagonalMatrix") := rfl
#print axioms recovered_4
noncomputable abbrev descendingDiagonalMatrix := @recovered_4

private theorem recovered_5 (x : Fin n → ℝ) : Antitone (x↓) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.antitone_descendingRearrangement")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.antitone_descendingRearrangement") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.antitone_descendingRearrangement") <;> assumption

#print axioms recovered_5

private theorem recovered_6 (x : Fin n → ℝ) :
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (x↓)
    let hA : A.IsHermitian := by
      simp [A]
    hA.eigenvalues₀ = fun j : Fin (Fintype.card (Fin n)) ↦ x↓ (Fin.cast (by simp) j) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.diagonal_eigenvalues_zero_indexed")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.diagonal_eigenvalues_zero_indexed") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.diagonal_eigenvalues_zero_indexed") <;> assumption

#print axioms recovered_6

private theorem recovered_7 (x : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), symmetricEigenvalues_7_23 (descendingDiagonalMatrix x) = x↓ ∘ σ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.symmetricEigenvalues_descendingDiagonalMatrix_eq_comp_perm")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.symmetricEigenvalues_descendingDiagonalMatrix_eq_comp_perm") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.symmetricEigenvalues_descendingDiagonalMatrix_eq_comp_perm") <;> assumption

#print axioms recovered_7

private theorem recovered_8 (x : Fin n → ℝ) : (x↓)↓ = x↓ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.descendingRearrangement_idem")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.descendingRearrangement_idem") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_23.0.descendingRearrangement_idem") <;> assumption

#print axioms recovered_8

theorem HasPermutationSymmetricEigenvalueFactorization.recovered_9
    {g : 𝕊 → EReal} (hg : HasPermutationSymmetricEigenvalueFactorization g) :
    IsProperExtendedRealFunction g := by
  first
  | exact _root_.HasPermutationSymmetricEigenvalueFactorization.isProper
  | exact _root_.HasPermutationSymmetricEigenvalueFactorization.isProper (g := g) (hg := hg)
  | solve | apply _root_.HasPermutationSymmetricEigenvalueFactorization.isProper <;> assumption

#print axioms HasPermutationSymmetricEigenvalueFactorization.recovered_9


instance (g : 𝕊 → EReal) [hg : IsSymmetricSpectralFunction g] :
    IsProperExtendedRealFunction g :=
  hg.has_permutation_symmetric_eigenvalue_factorization.isProper

-- Proof sketch: take the representing permutation-symmetric function on `ℝ^n` to be the constant
-- zero function; then `0 = 0 ∘ symmetricEigenvalues` and the helper instance supplies the source
-- properness and permutation symmetry.
/-  The constant zero extended-real-valued function on `𝕊^n` is a symmetric spectral function. -/

instance : IsSymmetricSpectralFunction (fun _ : 𝕊 ↦ (0 : EReal)) := by
  refine ⟨?_⟩
  let hperm : IsPermutationSymmetricFunction (fun _ : Fin n → ℝ ↦ (0 : EReal)) := inferInstance
  -- Use the constant zero profile on `ℝ^n`; its composition with `symmetricEigenvalues` is still
  -- the constant zero function on `𝕊^n`.
  refine
    HasPermutationSymmetricEigenvalueFactorization.mk
      (fun _ : Fin n → ℝ ↦ (0 : EReal))
      hperm.toIsProperExtendedRealFunction
      hperm
      ?_
  ext X
  simp

end


end


end Recovery_F_65dcab3a4373f82ad6da4f20
