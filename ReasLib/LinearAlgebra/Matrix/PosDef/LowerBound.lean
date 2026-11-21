/-
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Matrix.Order
public import ReasLib.LinearAlgebra.Matrix.PosDef.Sylvester

public section

noncomputable section

universe u

open scoped MatrixOrder

namespace Matrix

/- ReasLib/LinearAlgebra/Matrix/PosDef/LowerBound.lean:
Positive definiteness from a strict scalar Loewner lower bound. -/
/-- A strict scalar Loewner lower bound makes a real finite matrix positive definite. -/
theorem posDef_of_loewner_lowerBound
    {n : Type u} [Finite n] [DecidableEq n]
    {A : Matrix n n ℝ} {m : ℝ} (hm : 0 < m)
    (h : m • (1 : Matrix n n ℝ) ≤ A) : A.PosDef := by
  have hdiff : (A - m • (1 : Matrix n n ℝ)).PosSemidef :=
    le_iff.mp h
  have hscalar : (m • (1 : Matrix n n ℝ)).PosDef :=
    PosDef.smul PosDef.one hm
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
    hscalar.add_posSemidef hdiff

/- ReasLib/LinearAlgebra/Matrix/PosDef/LowerBound.lean:
Positive definiteness from a strict quadratic-form lower bound for a Hermitian matrix. -/
/-- A Hermitian real matrix with a strictly positive quadratic-form lower bound is positive
definite. -/
theorem posDef_of_quadraticForm_lowerBound
    {n : Type u} [Fintype n]
    {A : Matrix n n ℝ} {m : ℝ} (hA : A.IsHermitian) (hm : 0 < m)
    (hquad : ∀ x : n → ℝ,
      m * (star x ⬝ᵥ x) ≤ star x ⬝ᵥ (A *ᵥ x)) : A.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos hA
  intro x hx
  exact (mul_pos hm (dotProduct_star_self_pos_iff.mpr hx)).trans_le (hquad x)

section

open scoped ComplexOrder

/-- A complex Hermitian two-by-two matrix with entry norms bounded by a positive
real number `B` becomes positive definite after adding `4 * B` times the identity. -/
theorem IsHermitian.posDef_add_smul_one_of_entry_bound
    {A : Matrix (Fin 2) (Fin 2) ℂ} {B : ℝ} (hA : A.IsHermitian)
    (hB : 0 < B) (hentry : ∀ i j : Fin 2, ‖A i j‖ ≤ B) :
    (A + ((4 * B : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef := by
  have ha : -B ≤ (A 0 0).re :=
    (abs_le.mp ((Complex.abs_re_le_norm (A 0 0)).trans (hentry 0 0))).1
  have hd : -B ≤ (A 1 1).re :=
    (abs_le.mp ((Complex.abs_re_le_norm (A 1 1)).trans (hentry 1 1))).1
  have hb : Complex.normSq (A 0 1) ≤ B ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    simpa only [pow_two] using
      (mul_le_mul (hentry 0 1) (hentry 0 1) (norm_nonneg _) hB.le)
  have h00 : 0 < (A 0 0).re + 4 * B := by linarith
  have hp : (3 * B) * (3 * B) ≤
      ((A 0 0).re + 4 * B) * ((A 1 1).re + 4 * B) := by
    apply mul_le_mul <;> linarith
  have hdet : 0 < ((A 0 0).re + 4 * B) * ((A 1 1).re + 4 * B) -
      Complex.normSq (A 0 1) := by nlinarith [sq_pos_of_pos hB]
  have hform : A + ((4 * B : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ADMM.UnitCircle.hermitianTwoByTwo
        ((A 0 0).re + 4 * B) ((A 1 1).re + 4 * B) (A 0 1) := by
    conv_lhs => rw [ADMM.UnitCircle.hermitian_eq_twoByTwo hA]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ADMM.UnitCircle.hermitianTwoByTwo]
  rw [hform]
  exact ADMM.UnitCircle.hermitianTwoByTwo_posDef h00 hdet

end

end Matrix
