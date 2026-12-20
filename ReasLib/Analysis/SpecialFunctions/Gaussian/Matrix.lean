/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.Haar.Complex
public import ReasLib.Analysis.Matrix.Accretive
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp

/-! # Gaussian integrals for strictly accretive matrices -/

@[expose] public noncomputable section

open CStarAlgebra Complex ComplexOrder Finset Matrix MatrixOrder MeasureTheory PiLp

variable {ι : Type*} [Fintype ι]

namespace GaussianFourier

/-- Lebesgue measure on ℂ^ι divided by π to the power of the number of coordinates. -/
noncomputable def normalizedVolume (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  NNReal.pi⁻¹ ^ Fintype.card ι • volume

instance : (normalizedVolume ι).IsAddHaarMeasure := .nnreal_smul _ (by simp [NNReal.pi_ne_zero])


variable [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- A strictly accretive matrix can be diagonalized by congruence so that
every diagonal entry has positive real part. -/
theorem exists_conj_diagonal (hA : A.IsAccretive) :
    ∃ (p : GL ι ℂ) (d : ι → ℂ), A = p.1ᴴ * diagonal d * p.1 ∧ ∀ i, 0 < (d i).re := by
  have ⟨_, ⟨B, rfl⟩, hB⟩ := isStrictlyPositive_iff_eq_star_mul_self.1 hA.isStrictlyPositive
  have k := ((imaginaryPart A).2.conjugate' B⁻¹).isHermitian
  exact
      ⟨Unitary.toUnits k.eigenvectorUnitary⁻¹ * B, I • _ + ofReal 2⁻¹ • 1, by
    erw [← diagonal_add, diagonal_smul, ← k.conjStarAlgAut_star_eigenvectorUnitary]
    simp [mul_assoc, ← star_eq_conjTranspose, mul_add, add_mul, ← hB, smul_smul, imaginaryPart,
      ← mul_assoc _ (star _), ← star_mul]; module⟩

/-- Complex Gaussian integral: if A + A* is positive definite, then for every vector a the
integral of exp(−x*A(x − a)) over x in ℂ^ι, for Lebesgue measure divided by π^|ι|, equals
(det A)⁻¹. -/
lemma integral_cexp_neg_dotProduct_mulVec (hA : A.IsAccretive) a : ∫ x, exp (-(star x ⬝ᵥ A *ᵥ (x - a))) ∂normalizedVolume ι =
  A.det⁻¹ := by
  obtain ⟨p, d, rfl, h⟩ := exists_conj_diagonal hA
  have hadj (B : Matrix ι ι ℂ) (x y) :
      star (B *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Bᴴ *ᵥ y := by rw [star_mulVec, dotProduct_mulVec]
  simp [← mulVec_mulVec, ← hadj]
  convert (congr(∏ i, $(GaussianFourier.integral_cexp_neg_mul_sum_add _ (d i • (p *ᵥ a) i •
   ![1, -I]) ▸ volume_preserving_equiv_pi.integral_comp' _)) ▸ integral_fintype_prod_volume_eq_prod
   _) ▸ ((Measure.map_mulVec_haar (μ := normalizedVolume ι) p.det_ne_zero).trans (smul_smul ..) ▸ integral_map
    (by fun_prop) (by fun_prop)).symm.trans (integral_smul_measure ..)
    using 1 <;> simp [← exp_sum, field, dotProduct, mulVec_diagonal, mulVec_sub, mul_pow,
    re_eq_add_conj, im_eq_sub_conj, ← sum_neg_distrib] <;> grind [I_sq, mul_conj']

end GaussianFourier

end
