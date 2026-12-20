/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Bilateral Fourier synthesis

Fourier synthesis is a complex linear isometry from square-summable sequences on `ℤ`
onto `L²` of the unit additive circle with Haar probability measure. The Fourier
coefficients recover the input sequence, and Parseval's identities identify sequence
norms and inner products with circle integrals.

Delaying a sequence by `j` sends its `k`th coordinate to the old coordinate at `k - j`.
Under synthesis this delay becomes multiplication by the `j`th Fourier character,
which yields shifted inner-product formulas and preserves the norm.
-/

@[expose] public section

namespace ADMM.UnitCircle.Fourier

open MeasureTheory
open scoped ENNReal ComplexConjugate BigOperators

noncomputable section

/-- The period one is positive, as required for the normalized Haar measure on the circle. -/
instance unitPeriodPos : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Square-summable complex sequences indexed by all integers. -/
abbrev TimeSequence := lp (fun _ : ℤ ↦ ℂ) 2
/-- Complex square-integrable functions on the period-one circle with Haar probability measure,
modulo almost-everywhere equality. -/
abbrev CircleL2 := Lp ℂ 2 (@AddCircle.haarAddCircle (1 : ℝ) unitPeriodPos)

/-- Bilateral Fourier synthesis is the inverse Fourier-basis representation on the
period-one circle with Haar probability measure. -/
noncomputable def transform : TimeSequence ≃ₗᵢ[ℂ] CircleL2 :=
  (@fourierBasis 1 unitPeriodPos).repr.symm

/-- Bilateral Fourier synthesis preserves the norm of the input sequence. -/
@[simp] theorem transform_norm (x : TimeSequence) : ‖transform x‖ = ‖x‖ :=
  transform.norm_map x

/-- The Fourier coefficients of the synthesized function are the coordinates of the input sequence. -/
@[simp] theorem fourierCoeff_transform (x : TimeSequence) (k : ℤ) :
    fourierCoeff (transform x) k = x k := by
  rw [← fourierBasis_repr]
  exact congrArg (fun y : TimeSequence ↦ y k) (transform.symm_apply_apply x)

/-- Parseval for the actual bilateral sequence, with no pointwise Fourier-series assumption. -/
theorem transform_parseval (x : TimeSequence) :
    (∑' k : ℤ, ‖x k‖ ^ 2) =
      ∫ t : AddCircle (1 : ℝ), ‖transform x t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  simpa only [fourierCoeff_transform] using tsum_sq_fourierCoeff (transform x)

/-- The polarized Parseval identity, retaining the complex pairing. -/
theorem transform_inner (x y : TimeSequence) :
    (∑' k : ℤ, conj (x k) * y k) =
      ∫ t : AddCircle (1 : ℝ), conj (transform x t) * transform y t
        ∂AddCircle.haarAddCircle := by
  have h := transform.inner_map_map x y
  rw [lp.inner_eq_tsum, L2.inner_def] at h
  simpa only [RCLike.inner_apply'] using h.symm

/-- The conjugate product of two bilateral Fourier syntheses is integrable for normalized
Haar measure by L² Cauchy–Schwarz. -/
theorem transformed_pair_integrable (x y : TimeSequence) :
    Integrable (fun t ↦ conj (transform x t) * transform y t) AddCircle.haarAddCircle := by
  simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) (transform x) (transform y)

/-- The complex inner product of two bilateral sequences equals the Haar integral of the
conjugate product of their Fourier syntheses. -/
theorem transformed_pair_integral (x y : TimeSequence) :
    inner ℂ x y = ∫ t : AddCircle (1 : ℝ),
      conj (transform x t) * transform y t ∂AddCircle.haarAddCircle := by
  rw [lp.inner_eq_tsum]
  simpa only [RCLike.inner_apply'] using transform_inner x y

/-- The squared complex modulus of a bilateral Fourier synthesis is Haar integrable. -/
theorem transformed_normSq_integrable (x : TimeSequence) :
    Integrable (fun t ↦ Complex.normSq (transform x t)) AddCircle.haarAddCircle := by
  have h := (transformed_pair_integrable x x).re
  simpa [Complex.mul_re, Complex.normSq_apply] using h

/-- The Haar integral of the squared complex modulus of a bilateral Fourier synthesis equals
the squared norm of the input sequence. -/
theorem transformed_normSq_integral (x : TimeSequence) :
    (∫ t : AddCircle (1 : ℝ), Complex.normSq (transform x t)
      ∂AddCircle.haarAddCircle) = ‖x‖ ^ 2 := by
  have h := congrArg Complex.re (transformed_pair_integral x x)
  change RCLike.re (inner ℂ x x) = RCLike.re (∫ t : AddCircle (1 : ℝ),
    conj (transform x t) * transform x t ∂AddCircle.haarAddCircle) at h
  rw [← integral_re (transformed_pair_integrable x x),
    ← norm_sq_eq_re_inner (𝕜 := ℂ)] at h
  simpa [Complex.mul_re, Complex.normSq_apply] using h.symm

/-- Multiplication by a Fourier character preserves square integrability. -/
noncomputable def characterMultiply (j : ℤ) (f : CircleL2) : CircleL2 :=
  ((ContinuousMap.memLp (p := ∞) (μ := AddCircle.haarAddCircle) ℂ (fourier j)).fun_mul
    (Lp.memLp f)).toLp (fun t ↦ fourier j t * f t)

/-- Multiplication by a Fourier character is represented almost everywhere by the pointwise product. -/
theorem characterMultiply_ae (j : ℤ) (f : CircleL2) :
    characterMultiply j f =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ fourier j t * f t) :=
  MemLp.coeFn_toLp _

/-- Multiplying by the `j`th character shifts each Fourier coefficient by `j`. -/
theorem fourierCoeff_characterMultiply (j : ℤ) (f : CircleL2) (k : ℤ) :
    fourierCoeff (characterMultiply j f) k = fourierCoeff f (k - j) := by
  rw [fourierCoeff_congr_ae (characterMultiply_ae j f)]
  simp only [fourierCoeff, smul_eq_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t ↦ by
    change fourier (-k) t * (fourier j t * f t) = fourier (-(k - j)) t * f t
    rw [← mul_assoc, ← fourier_add]
    congr 2
    ring

/-- Integer delay on all bilateral square-summable sequences, obtained by transporting
Fourier-character multiplication through synthesis. -/
noncomputable def delay (j : ℤ) (x : TimeSequence) : TimeSequence :=
  transform.symm (characterMultiply j (transform x))

/-- The coordinate at `k` after delay by `j` is the original coordinate at `k - j`. -/
@[simp] theorem delay_apply (j : ℤ) (x : TimeSequence) (k : ℤ) :
    delay j x k = x (k - j) := by
  change fourierBasis.repr (characterMultiply j (transform x)) k = _
  rw [fourierBasis_repr, fourierCoeff_characterMultiply, fourierCoeff_transform]

/-- In the complex inner product of bilateral square-summable sequences,
a delay in the first argument transfers to the second with the opposite sign. -/
theorem delay_inner_swap (j : ℤ) (G X : TimeSequence) :
    inner ℂ (delay j G) X = inner ℂ G (delay (-j) X) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [RCLike.inner_apply', delay_apply]
  have heq := (Equiv.addRight j).tsum_eq (fun k : ℤ ↦ conj (G (k - j)) * X k)
  change (∑' k : ℤ, conj (G (k + j - j)) * X (k + j)) =
    (∑' k : ℤ, conj (G (k - j)) * X k) at heq
  rw [← heq]
  apply tsum_congr
  intro k
  simp only [add_sub_cancel_right, sub_neg_eq_add]

/-- Synthesizing a sequence delayed by `j` multiplies its synthesis by the `j`th Fourier character. -/
@[simp] theorem transform_delay (j : ℤ) (x : TimeSequence) :
    transform (delay j x) = characterMultiply j (transform x) :=
  transform.apply_symm_apply _

/-- The complex pairing against an integer-delayed sequence equals the Haar integral
of the pairing against its character-modulated Fourier synthesis. -/
theorem delay_pairing_parseval (j : ℤ) (x y : TimeSequence) :
    (∑' k : ℤ, conj (x k) * y (k - j)) =
      ∫ t : AddCircle (1 : ℝ), conj (transform x t) *
        (fourier j t * transform y t) ∂AddCircle.haarAddCircle := by
  have h := transform_inner x (delay j y)
  simp only [delay_apply, transform_delay] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [characterMultiply_ae j (transform y)] with t ht
  rw [ht]

/-- The orientation makes a positive time delay correspond to a negative power. -/
def circlePoint (t : AddCircle (1 : ℝ)) : ℂ := fourier (-1) t

/-- The oriented circle coordinate has complex norm one at every point. -/
@[simp] theorem circlePoint_norm (t : AddCircle (1 : ℝ)) : ‖circlePoint t‖ = 1 :=
  Circle.norm_coe _

/-- The inverse of the oriented circle coordinate is the character of index one. -/
theorem circlePoint_inv (t : AddCircle (1 : ℝ)) : (circlePoint t)⁻¹ = fourier 1 t := by
  apply inv_eq_of_mul_eq_one_right
  change fourier (-1) t * fourier 1 t = 1
  rw [← fourier_add]
  norm_num [fourier_zero]

/-- A Fourier character of natural index is the corresponding power of the first character. -/
theorem character_nat (j : ℕ) (t : AddCircle (1 : ℝ)) :
    fourier (j : ℤ) t = fourier 1 t ^ j := by
  induction j with
  | zero => simp
  | succ j ih => simp only [Nat.cast_succ, fourier_add, ih, pow_succ]

/-- The character of index `j` is the `j`th power of the inverse circle coordinate. -/
theorem backward_character (j : ℕ) (t : AddCircle (1 : ℝ)) :
    fourier (j : ℤ) t = ((circlePoint t)⁻¹) ^ j := by
  rw [circlePoint_inv, character_nat]

/-- The character of index `-j` is the `j`th power of the oriented circle coordinate. -/
theorem forward_character (j : ℕ) (t : AddCircle (1 : ℝ)) :
    fourier (-(j : ℤ)) t = circlePoint t ^ j := by
  rw [fourier_neg, character_nat]
  simp only [circlePoint, fourier_neg, map_pow]

/-- Bilateral Fourier synthesis of the zero sequence is zero almost everywhere. -/
theorem transform_zero_ae :
    transform 0 =ᵐ[AddCircle.haarAddCircle] (fun _ ↦ (0 : ℂ)) := by
  rw [map_zero]
  exact Lp.coeFn_zero _ _ _

/-- Bilateral Fourier synthesis of a finite sum agrees almost everywhere with the
pointwise sum of the synthesized sequences. -/
theorem transform_finsetSum_ae {ι : Type*} (s : Finset ι) (f : ι → TimeSequence) :
    transform (∑ i ∈ s, f i) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ ∑ i ∈ s, transform (f i) t) := by
  rw [map_sum]
  exact Lp.coeFn_fun_finsetSum s (fun i ↦ transform (f i))

/-- The synthesis of a sum is represented almost everywhere by the sum of the syntheses. -/
theorem transform_add_ae (x y : TimeSequence) :
    transform (x + y) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ transform x t + transform y t) := by
  rw [map_add]
  filter_upwards [Lp.coeFn_add (transform x) (transform y)] with t ht
  exact ht

/-- The synthesis of a difference is represented almost everywhere by the difference of the syntheses. -/
theorem transform_sub_ae (x y : TimeSequence) :
    transform (x - y) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ transform x t - transform y t) := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (transform x) (transform y)] with t ht
  exact ht

/-- The synthesis of a negated sequence is represented almost everywhere by the negated synthesis. -/
theorem transform_neg_ae (x : TimeSequence) :
    transform (-x) =ᵐ[AddCircle.haarAddCircle] (fun t ↦ -transform x t) := by
  rw [map_neg]
  filter_upwards [Lp.coeFn_neg (transform x)] with t ht
  exact ht

/-- Synthesis of a complex scalar multiple is represented almost everywhere by pointwise multiplication
by that scalar. -/
theorem transform_smul_ae (c : ℂ) (x : TimeSequence) :
    transform (c • x) =ᵐ[AddCircle.haarAddCircle] (fun t ↦ c * transform x t) := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (transform x)] with t ht
  exact ht

/-- Synthesis after an integer delay `j` is represented almost everywhere by multiplication
by the Fourier character of index `j`. -/
theorem transform_delay_ae (j : ℤ) (x : TimeSequence) :
    transform (delay j x) =ᵐ[AddCircle.haarAddCircle]
      (fun t ↦ fourier j t * transform x t) := by
  rw [transform_delay]
  exact characterMultiply_ae j (transform x)

/-- Bilateral time shifts are isometries, proved from the actual Fourier transform. -/
theorem delay_norm (j : ℤ) (x : TimeSequence) : ‖delay j x‖ = ‖x‖ := by
  have h : ‖delay j x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← transformed_normSq_integral, ← transformed_normSq_integral]
    apply integral_congr_ae
    filter_upwards [transform_delay_ae j x] with t ht
    rw [ht, Complex.normSq_mul, Complex.normSq_eq_norm_sq (fourier j t),
      fourier_apply, Circle.norm_coe]
    simp
  nlinarith [norm_nonneg (delay j x), norm_nonneg x]

end

end ADMM.UnitCircle.Fourier
