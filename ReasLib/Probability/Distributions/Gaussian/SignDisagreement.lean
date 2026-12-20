/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Sign disagreement of Gaussian projections

The projections of a standard Gaussian vector onto two unit vectors form a
pair of standard real Gaussians with correlation equal to the inner product
of the unit vectors. The probability that exactly one projection is positive
is the angle between the vectors divided by `π`. The proof reduces to two
independent standard Gaussian coordinates and computes the angular measure
of the sign event in polar coordinates.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Chapter 10.
-/

public section

open scoped ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

variable {n : ℕ}

/-- The two inner products with `u` and `v`, bundled as a continuous linear map into two-dimensional
Euclidean space. -/
@[expose] noncomputable def stdGaussianInnerPairCLM
    (u v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![innerSL ℝ u, innerSL ℝ v])

/-- The inner-pair map has the expected two coordinates. -/
@[simp] lemma stdGaussianInnerPairCLM_apply
    (u v g : EuclideanSpace ℝ (Fin n)) :
    stdGaussianInnerPairCLM u v g =
      WithLp.toLp 2 ![dotProduct g u, dotProduct g v] := by
  -- Evaluate the two inner-product functionals coordinatewise.
  ext i
  fin_cases i <;>
    simp [stdGaussianInnerPairCLM, innerSL_apply_apply, PiLp.inner_apply,
      dotProduct, mul_comm]

/-- The canonical correlated pair with correlation `ρ`, obtained from two independent standard
coordinates. -/
@[expose] noncomputable def stdGaussianCorrelatedPairCLM (ρ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![EuclideanSpace.proj 0,
        ρ • EuclideanSpace.proj 0 + Real.sqrt (1 - ρ ^ 2) • EuclideanSpace.proj 1])

/-- The correlated-pair map has its defining coordinate formula. -/
@[simp] lemma stdGaussianCorrelatedPairCLM_apply
    (ρ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    stdGaussianCorrelatedPairCLM ρ z =
      WithLp.toLp 2 ![z 0, ρ * z 0 + Real.sqrt (1 - ρ ^ 2) * z 1] := by
  -- Evaluate the coordinate projections and scalar linear combinations.
  ext i
  fin_cases i <;> simp [stdGaussianCorrelatedPairCLM]

/-- The adjoint of the inner-pair map sends the first coordinate vector to `u`. -/
private lemma stdGaussianInnerPairCLM_adjoint_basis_zero
    (u v : EuclideanSpace ℝ (Fin n)) :
    (stdGaussianInnerPairCLM u v).adjoint
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) = u := by
  -- Test the adjoint identity against an arbitrary ambient vector.
  apply ext_inner_left ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [stdGaussianInnerPairCLM_apply, PiLp.inner_apply, dotProduct, mul_comm]

/-- The adjoint of the inner-pair map sends the second coordinate vector to `v`. -/
private lemma stdGaussianInnerPairCLM_adjoint_basis_one
    (u v : EuclideanSpace ℝ (Fin n)) :
    (stdGaussianInnerPairCLM u v).adjoint
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1) = v := by
  -- Test the adjoint identity against an arbitrary ambient vector.
  apply ext_inner_left ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [stdGaussianInnerPairCLM_apply, PiLp.inner_apply, dotProduct, mul_comm]

/-- The first coordinate vector is fixed by the adjoint of the correlated-pair map. -/
private lemma stdGaussianCorrelatedPairCLM_adjoint_basis_zero (ρ : ℝ) :
    (stdGaussianCorrelatedPairCLM ρ).adjoint
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 := by
  -- The first output coordinate is exactly the first input coordinate.
  apply ext_inner_left ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [stdGaussianCorrelatedPairCLM_apply, PiLp.inner_apply]

/-- The second coordinate vector pulls back to the correlation vector
`ρ e₀ + √(1 - ρ²) e₁`. -/
private lemma stdGaussianCorrelatedPairCLM_adjoint_basis_one (ρ : ℝ) :
    (stdGaussianCorrelatedPairCLM ρ).adjoint
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1) =
      ρ • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 +
        Real.sqrt (1 - ρ ^ 2) • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 := by
  -- The second output coordinate is the stated linear combination.
  apply ext_inner_left ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [stdGaussianCorrelatedPairCLM_apply, PiLp.inner_apply, mul_comm]

/-- The Gaussian inner pair of two unit vectors has the same law as the canonical correlated
two-coordinate Gaussian pair. -/
lemma stdGaussianInnerPair_map_eq_correlatedPair
    (u v : EuclideanSpace ℝ (Fin n))
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (stdGaussianInnerPairCLM u v) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).map
        (stdGaussianCorrelatedPairCLM (dotProduct u v)) := by
  let ρ : ℝ := dotProduct u v
  have hu_inner : ⟪u, u⟫_ℝ = 1 := by
    rw [PiLp.inner_apply]
    simpa [dotProduct, pow_two] using hu
  have hv_inner : ⟪v, v⟫_ℝ = 1 := by
    rw [PiLp.inner_apply]
    simpa [dotProduct, pow_two] using hv
  have hu_norm : ‖u‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hu_inner
    nlinarith [norm_nonneg u]
  have hv_norm : ‖v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hv_inner
    nlinarith [norm_nonneg v]
  have hρ : ρ ∈ Set.Icc (-1 : ℝ) 1 := by
    simpa [ρ, PiLp.inner_apply, dotProduct, mul_comm] using
      (real_inner_mem_Icc_of_norm_eq_one hu_norm hv_norm)
  have hsquare : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := by
    rw [Real.sq_sqrt]
    nlinarith [hρ.1, hρ.2]
  have hmean_left :
      ∫ z, z ∂((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (stdGaussianInnerPairCLM u v)) = 0 := by
    rw [(stdGaussianInnerPairCLM u v).integral_id_map
      ProbabilityTheory.IsGaussian.integrable_id,
      ProbabilityTheory.integral_id_stdGaussian, map_zero]
  have hmean_right :
      ∫ z, z ∂((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).map
        (stdGaussianCorrelatedPairCLM ρ)) = 0 := by
    rw [(stdGaussianCorrelatedPairCLM ρ).integral_id_map
      ProbabilityTheory.IsGaussian.integrable_id,
      ProbabilityTheory.integral_id_stdGaussian, map_zero]
  -- Gaussian uniqueness now reduces the law equality to its four covariance entries.
  apply ProbabilityTheory.IsGaussian.ext
  · simpa only [id_eq] using hmean_left.trans hmean_right.symm
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      ProbabilityTheory.covarianceBilin_map ProbabilityTheory.IsGaussian.memLp_two_id,
      ProbabilityTheory.covarianceBilin_map ProbabilityTheory.IsGaussian.memLp_two_id,
      ProbabilityTheory.covarianceBilin_stdGaussian,
      ProbabilityTheory.covarianceBilin_stdGaussian]
    have hleftAdj (i : Fin 2) :
        (stdGaussianInnerPairCLM u v).adjoint
            ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) = ![u, v] i := by
      fin_cases i
      · simpa using stdGaussianInnerPairCLM_adjoint_basis_zero u v
      · simpa using stdGaussianInnerPairCLM_adjoint_basis_one u v
    have hrightAdj (i : Fin 2) :
        (stdGaussianCorrelatedPairCLM ρ).adjoint
            ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) =
          ![(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0,
            ρ • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 +
              Real.sqrt (1 - ρ ^ 2) • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1] i := by
      fin_cases i
      · simpa using stdGaussianCorrelatedPairCLM_adjoint_basis_zero ρ
      · simpa using stdGaussianCorrelatedPairCLM_adjoint_basis_one ρ
    have huv_inner : ⟪u, v⟫_ℝ = ρ := by
      rw [PiLp.inner_apply]
      simp [ρ, dotProduct, mul_comm]
    have hvu_inner : ⟪v, u⟫_ℝ = ρ := by
      exact (real_inner_comm u v).trans huv_inner
    have hu_innerSL : ((innerSL ℝ) u) u = 1 := hu_inner
    have hv_innerSL : ((innerSL ℝ) v) v = 1 := hv_inner
    have huv_innerSL : ((innerSL ℝ) u) v = ρ := huv_inner
    have hvu_innerSL : ((innerSL ℝ) v) u = ρ := hvu_inner
    have hright00 :
        ((innerSL ℝ) ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0))
            ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) = 1 := by
      simp
    have hright01 :
        ((innerSL ℝ) ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0))
            (ρ • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 +
              Real.sqrt (1 - ρ ^ 2) • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1) = ρ := by
      simp [PiLp.inner_apply]
    have hright10 :
        ((innerSL ℝ)
            (ρ • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 +
              Real.sqrt (1 - ρ ^ 2) • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1))
            ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) = ρ := by
      simp [PiLp.inner_apply]
    have hright11 :
        ((innerSL ℝ)
            (ρ • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 +
              Real.sqrt (1 - ρ ^ 2) • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1))
            (ρ • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 +
              Real.sqrt (1 - ρ ^ 2) • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1) = 1 := by
      simp [PiLp.inner_apply]
      nlinarith [hsquare]
    rw [hleftAdj i, hleftAdj j, hrightAdj i, hrightAdj j]
    fin_cases i <;> fin_cases j
    · simpa only [Matrix.cons_val_zero', Matrix.cons_val_succ'] using hu_innerSL.trans hright00.symm
    · simpa only [Matrix.cons_val_zero', Matrix.cons_val_succ'] using huv_innerSL.trans hright01.symm
    · simpa only [Matrix.cons_val_zero', Matrix.cons_val_succ'] using hvu_innerSL.trans hright10.symm
    · simpa only [Matrix.cons_val_zero', Matrix.cons_val_succ'] using hv_innerSL.trans hright11.symm

/-- The product of two standard real Gaussian measures has the usual radial density on `ℝ × ℝ`. -/
lemma gaussianRealProd_eq_radialDensity :
    (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1) =
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).withDensity
        (fun z ↦ ENNReal.ofReal
          ((2 * Real.pi)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2))) := by
  -- Multiply the two one-dimensional Gaussian densities and combine their exponentials.
  have hone_ne : (1 : ℝ≥0) ≠ 0 := by norm_num
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hone_ne,
    MeasureTheory.prod_withDensity
      (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (ProbabilityTheory.measurable_gaussianPDF 0 1),
    ← MeasureTheory.Measure.volume_eq_prod]
  · congr 1
    funext z
    simp only [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal,
      NNReal.coe_one, sub_zero, mul_one]
    have hfirst_nonneg :
        0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z.1 ^ 2 / 2) := by
      positivity
    rw [← ENNReal.ofReal_mul hfirst_nonneg]
    congr 1
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
    have hsqrt_sq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := by
      rw [Real.sq_sqrt]
      positivity
    have hnormalization :
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
          (2 * Real.pi)⁻¹ := by
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
            (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))⁻¹ := by
              rw [mul_inv]
        _ = (2 * Real.pi)⁻¹ := by rw [← pow_two, hsqrt_sq]
    calc
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z.1 ^ 2 / 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z.2 ^ 2 / 2)) =
          ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.exp (-z.1 ^ 2 / 2) * Real.exp (-z.2 ^ 2 / 2)) := by ring
      _ = (2 * Real.pi)⁻¹ *
            Real.exp ((-z.1 ^ 2 / 2) + (-z.2 ^ 2 / 2)) := by
          rw [hnormalization, Real.exp_add]
      _ = (2 * Real.pi)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2) := by
          congr 1
          ring

/-- On the fundamental interval `(-π, π)`, cosine is positive exactly on
`(-π / 2, π / 2)`. -/
private lemma cos_pos_iff_of_mem_Ioo_neg_pi_pi
    {theta : ℝ} (htheta : theta ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 < Real.cos theta ↔ theta ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  constructor
  · intro hcos
    constructor
    · by_contra hleft
      have htheta_le : theta ≤ -(Real.pi / 2) := le_of_not_gt hleft
      have hneg_mem : -theta ∈ Set.Icc (Real.pi / 2) (Real.pi + Real.pi / 2) := by
        constructor <;> linarith [htheta.1, Real.pi_pos]
      have hnonpos := Real.cos_nonpos_of_pi_div_two_le_of_le hneg_mem.1 hneg_mem.2
      rw [Real.cos_neg] at hnonpos
      linarith
    · by_contra hright
      have htheta_ge : Real.pi / 2 ≤ theta := le_of_not_gt hright
      have hupper : theta ≤ Real.pi + Real.pi / 2 := by
        linarith [htheta.2, Real.pi_pos]
      have hnonpos := Real.cos_nonpos_of_pi_div_two_le_of_le htheta_ge hupper
      linarith
  · exact Real.cos_pos_of_mem_Ioo

/-- On `(-2π, π)`, positivity of cosine is the union of its two relevant positive arcs. -/
private lemma cos_pos_iff_of_mem_Ioo_neg_two_pi_pi
    {theta : ℝ} (htheta : theta ∈ Set.Ioo (-(2 * Real.pi)) Real.pi) :
    0 < Real.cos theta ↔
      theta < -(3 * Real.pi / 2) ∨ theta ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  constructor
  · intro hcos
    by_cases hfar : theta < -(3 * Real.pi / 2)
    · exact Or.inl hfar
    · right
      constructor
      · by_contra hleft
        have htheta_le : theta ≤ -(Real.pi / 2) := le_of_not_gt hleft
        have hneg_mem : -theta ∈ Set.Icc (Real.pi / 2) (Real.pi + Real.pi / 2) := by
          constructor <;> linarith
        have hnonpos := Real.cos_nonpos_of_pi_div_two_le_of_le hneg_mem.1 hneg_mem.2
        rw [Real.cos_neg] at hnonpos
        linarith
      · by_contra hright
        have htheta_ge : Real.pi / 2 ≤ theta := le_of_not_gt hright
        have hupper : theta ≤ Real.pi + Real.pi / 2 := by
          linarith [htheta.2, Real.pi_pos]
        have hnonpos := Real.cos_nonpos_of_pi_div_two_le_of_le htheta_ge hupper
        linarith
  · intro htheta_pos
    rcases htheta_pos with hfar | hcentral
    · have hshift : theta + 2 * Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor <;> linarith [htheta.1]
      rw [← Real.cos_add_two_pi theta]
      exact Real.cos_pos_of_mem_Ioo hshift
    · exact Real.cos_pos_of_mem_Ioo hcentral

/-- Two half-plane signs whose normals make an angle `phi ∈ [0, π]` disagree on angular arcs of
total Lebesgue length `2 * phi`. -/
private lemma angularCosSignDisagreement_volume
    {phi : ℝ} (hphi : phi ∈ Set.Icc (0 : ℝ) Real.pi) :
    MeasureTheory.volume
        {theta : ℝ | theta ∈ Set.Ioo (-Real.pi) Real.pi ∧
          ((0 < Real.cos theta) ≠ (0 < Real.cos (theta - phi)))} =
      ENNReal.ofReal (2 * phi) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  by_cases hphi_half : phi ≤ Real.pi / 2
  · have hset :
        {theta : ℝ | theta ∈ Set.Ioo (-Real.pi) Real.pi ∧
          ((0 < Real.cos theta) ≠ (0 < Real.cos (theta - phi)))} =
        Set.Ioc (-(Real.pi / 2)) (phi - Real.pi / 2) ∪
          Set.Ico (Real.pi / 2) (phi + Real.pi / 2) := by
      ext theta
      by_cases htheta : theta ∈ Set.Ioo (-Real.pi) Real.pi
      · have hshift : theta - phi ∈ Set.Ioo (-(2 * Real.pi)) Real.pi := by
          constructor <;> linarith [htheta.1, htheta.2, hphi.1, hphi.2]
        rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioc, Set.mem_Ico,
          cos_pos_iff_of_mem_Ioo_neg_pi_pi htheta,
          cos_pos_iff_of_mem_Ioo_neg_two_pi_pi hshift]
        simp only [htheta, true_and, Set.mem_Ioo]
        grind
      · have hright_false :
            theta ∉ Set.Ioc (-(Real.pi / 2)) (phi - Real.pi / 2) ∪
              Set.Ico (Real.pi / 2) (phi + Real.pi / 2) := by
          intro hright
          apply htheta
          rcases hright with hright | hright
          · constructor <;> linarith [hright.1, hright.2, hphi.1]
          · constructor <;> linarith [hright.1, hright.2, hphi_half]
        constructor
        · intro hleft
          exact False.elim (htheta hleft.1)
        · intro hright
          exact False.elim (hright_false hright)
    rw [hset, MeasureTheory.measure_union]
    · rw [Real.volume_Ioc, Real.volume_Ico]
      have hleft : phi - Real.pi / 2 - -(Real.pi / 2) = phi := by ring
      have hright : phi + Real.pi / 2 - Real.pi / 2 = phi := by ring
      rw [hleft, hright, ← ENNReal.ofReal_add hphi.1 hphi.1]
      congr 1
      ring
    · refine Set.disjoint_left.2 ?_
      intro theta hleft hright
      simp only [Set.mem_Ioc] at hleft
      simp only [Set.mem_Ico] at hright
      linarith [hleft.2, hright.1, hphi_half]
    · exact measurableSet_Ico
  · have hphi_gt_half : Real.pi / 2 < phi := lt_of_not_ge hphi_half
    by_cases hphi_pi : phi = Real.pi
    · subst phi
      have hset :
          {theta : ℝ | theta ∈ Set.Ioo (-Real.pi) Real.pi ∧
            ((0 < Real.cos theta) ≠ (0 < Real.cos (theta - Real.pi)))} =
          Set.Ioo (-Real.pi) (-(Real.pi / 2)) ∪
            (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∪
              Set.Ioo (Real.pi / 2) Real.pi) := by
        ext theta
        by_cases htheta : theta ∈ Set.Ioo (-Real.pi) Real.pi
        · have hshift : theta - Real.pi ∈ Set.Ioo (-(2 * Real.pi)) Real.pi := by
            constructor <;> linarith [htheta.1, htheta.2]
          rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_union, Set.mem_Ioo,
            Set.mem_Ioo, Set.mem_Ioo, cos_pos_iff_of_mem_Ioo_neg_pi_pi htheta,
            cos_pos_iff_of_mem_Ioo_neg_two_pi_pi hshift]
          grind
        · have hright_false :
              theta ∉ Set.Ioo (-Real.pi) (-(Real.pi / 2)) ∪
                (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∪
                  Set.Ioo (Real.pi / 2) Real.pi) := by
            intro hright
            apply htheta
            rcases hright with hright | hright
            · constructor
              · exact hright.1
              · linarith [hright.2]
            · rcases hright with hright | hright
              · constructor
                · linarith [hright.1]
                · linarith [hright.2]
              · constructor
                · linarith [hright.1]
                · exact hright.2
          constructor
          · intro hleft
            exact False.elim (htheta hleft.1)
          · intro hright
            exact False.elim (hright_false hright)
      rw [hset, MeasureTheory.measure_union]
      · rw [MeasureTheory.measure_union]
        · simp only [Real.volume_Ioo]
          rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
          · congr 1
            ring
          all_goals nlinarith [Real.pi_pos]
        · refine Set.disjoint_left.2 ?_
          intro theta hleft hright
          simp only [Set.mem_Ioo] at hleft hright
          linarith
        · exact measurableSet_Ioo
      · refine Set.disjoint_left.2 ?_
        intro theta hleft hright
        simp only [Set.mem_Ioo] at hleft
        rcases hright with hright | hright
        · simp only [Set.mem_Ioo] at hright
          linarith
        · simp only [Set.mem_Ioo] at hright
          linarith
      · exact measurableSet_Ioo.union measurableSet_Ioo
    · have hphi_lt_pi : phi < Real.pi := lt_of_le_of_ne hphi.2 hphi_pi
      have hset :
          {theta : ℝ | theta ∈ Set.Ioo (-Real.pi) Real.pi ∧
            ((0 < Real.cos theta) ≠ (0 < Real.cos (theta - phi)))} =
          Set.Ioo (-Real.pi) (phi - 3 * Real.pi / 2) ∪
            (Set.Ioc (-(Real.pi / 2)) (phi - Real.pi / 2) ∪
              Set.Ico (Real.pi / 2) Real.pi) := by
        ext theta
        by_cases htheta : theta ∈ Set.Ioo (-Real.pi) Real.pi
        · have hshift : theta - phi ∈ Set.Ioo (-(2 * Real.pi)) Real.pi := by
            constructor <;> linarith [htheta.1, htheta.2, hphi.1, hphi.2]
          rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_union, Set.mem_Ioo,
            Set.mem_Ioc, Set.mem_Ico, cos_pos_iff_of_mem_Ioo_neg_pi_pi htheta,
            cos_pos_iff_of_mem_Ioo_neg_two_pi_pi hshift]
          grind
        · have hright_false :
              theta ∉ Set.Ioo (-Real.pi) (phi - 3 * Real.pi / 2) ∪
                (Set.Ioc (-(Real.pi / 2)) (phi - Real.pi / 2) ∪
                  Set.Ico (Real.pi / 2) Real.pi) := by
            intro hright
            apply htheta
            rcases hright with hright | hright
            · constructor <;> linarith [hright.1, hright.2, hphi.2]
            · rcases hright with hright | hright
              · constructor <;> linarith [hright.1, hright.2, hphi.1, hphi.2]
              · constructor <;> linarith [hright.1, hright.2]
          constructor
          · intro hleft
            exact False.elim (htheta hleft.1)
          · intro hright
            exact False.elim (hright_false hright)
      rw [hset, MeasureTheory.measure_union]
      · rw [MeasureTheory.measure_union]
        · simp only [Real.volume_Ioo, Real.volume_Ioc, Real.volume_Ico]
          rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
          · congr 1
            ring
          all_goals nlinarith [hphi.1, hphi.2]
        · refine Set.disjoint_left.2 ?_
          intro theta hleft hright
          simp only [Set.mem_Ioc] at hleft
          simp only [Set.mem_Ico] at hright
          linarith [hleft.2, hright.1, hphi_lt_pi]
        · exact measurableSet_Ico
      · refine Set.disjoint_left.2 ?_
        intro theta hleft hright
        simp only [Set.mem_Ioo] at hleft
        rcases hright with hright | hright
        · simp only [Set.mem_Ioc] at hright
          linarith [hleft.2, hright.1, hphi_gt_half]
        · simp only [Set.mem_Ico] at hright
          linarith [hleft.2, hright.1, hphi.2]
      · exact measurableSet_Ioc.union measurableSet_Ico

/-- The nonnegative radial factor appearing in the polar form of the planar standard Gaussian. -/
private noncomputable def stdGaussianRadialFactor (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal r * ENNReal.ofReal
    ((2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2) / 2))

/-- The angular sign-disagreement set for a separation angle `phi`. -/
private def angularCosSignDisagreement (phi : ℝ) : Set ℝ :=
  {theta : ℝ | theta ∈ Set.Ioo (-Real.pi) Real.pi ∧
    ((0 < Real.cos theta) ≠ (0 < Real.cos (theta - phi)))}

/-- The planar standard Gaussian mass of a correlated sign-disagreement cone factors as its radial
mass times the length of the corresponding angular arcs. -/
private lemma gaussianRealProd_disagreement_eq_radial_mul_angle
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))
        {z : ℝ × ℝ |
          (0 < z.1) ≠ (0 < ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)} =
      (∫⁻ r in Set.Ioi (0 : ℝ), stdGaussianRadialFactor r) *
        ENNReal.ofReal (2 * Real.arccos ρ) := by
  let phi : ℝ := Real.arccos ρ
  let planeEvent : Set (ℝ × ℝ) :=
    {z | (0 < z.1) ≠ (0 < ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)}
  have hphi : phi ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg ρ, Real.arccos_le_pi ρ⟩
  have hsin : Real.sqrt (1 - ρ ^ 2) = Real.sin phi := by
    dsimp [phi]
    exact (Real.sin_arccos ρ).symm
  have hcos : Real.cos phi = ρ := by
    dsimp [phi]
    exact Real.cos_arccos hρ.1 hρ.2
  have hplane_measurable : MeasurableSet planeEvent := by
    dsimp [planeEvent]
    have hfirst : MeasurableSet {z : ℝ × ℝ | 0 < z.1} :=
      (isOpen_lt continuous_const continuous_fst).measurableSet
    have hsecond : MeasurableSet
        {z : ℝ × ℝ | 0 < ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2} :=
      (isOpen_lt continuous_const
      (continuous_const.mul continuous_fst |>.add
        (continuous_const.mul continuous_snd))).measurableSet
    have hsymm : MeasurableSet
        (({z : ℝ × ℝ | 0 < z.1} \
            {z : ℝ × ℝ | 0 < ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2}) ∪
          ({z : ℝ × ℝ | 0 < ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2} \
            {z : ℝ × ℝ | 0 < z.1})) :=
      (hfirst.diff hsecond).union (hsecond.diff hfirst)
    convert hsymm using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
    tauto
  have hangle_measurable : MeasurableSet (angularCosSignDisagreement phi) := by
    dsimp [angularCosSignDisagreement]
    have hfirst : MeasurableSet {theta : ℝ | 0 < Real.cos theta} :=
      (isOpen_Ioi.preimage Real.continuous_cos).measurableSet
    have hsecond : MeasurableSet {theta : ℝ | 0 < Real.cos (theta - phi)} :=
      (isOpen_Ioi.preimage
        (Real.continuous_cos.comp (continuous_id.sub continuous_const))).measurableSet
    have hsymm : MeasurableSet
        (({theta : ℝ | 0 < Real.cos theta} \
            {theta : ℝ | 0 < Real.cos (theta - phi)}) ∪
          ({theta : ℝ | 0 < Real.cos (theta - phi)} \
            {theta : ℝ | 0 < Real.cos theta})) :=
      (hfirst.diff hsecond).union (hsecond.diff hfirst)
    refine measurableSet_Ioo.inter ?_
    refine Eq.mpr (congrArg (MeasurableSet : Set ℝ → Prop) ?_) hsymm
    ext theta
    change ((0 < Real.cos theta) ≠ (0 < Real.cos (theta - phi))) ↔
      (0 < Real.cos theta ∧ ¬0 < Real.cos (theta - phi)) ∨
        (0 < Real.cos (theta - phi) ∧ ¬0 < Real.cos theta)
    tauto
  have hpolar_point : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 •
          planeEvent.indicator
            (fun z ↦ ENNReal.ofReal
              ((2 * Real.pi)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2)))
            (polarCoord.symm p) =
        stdGaussianRadialFactor p.1 *
          (angularCosSignDisagreement phi).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 := by
    intro p hp
    rcases p with ⟨r, theta⟩
    have hr : 0 < r := hp.1
    have htheta : theta ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
    have hsecond :
        ρ * (polarCoord.symm (r, theta)).1 +
            Real.sqrt (1 - ρ ^ 2) * (polarCoord.symm (r, theta)).2 =
          r * Real.cos (theta - phi) := by
      rw [polarCoord_symm_apply, hsin, Real.cos_sub, hcos]
      ring
    have hsecond' :
        ρ * (r * Real.cos theta) + Real.sqrt (1 - ρ ^ 2) * (r * Real.sin theta) =
          r * Real.cos (theta - phi) := by
      simpa only [polarCoord_symm_apply] using hsecond
    have hradius :
        (polarCoord.symm (r, theta)).1 ^ 2 + (polarCoord.symm (r, theta)).2 ^ 2 = r ^ 2 := by
      rw [polarCoord_symm_apply]
      nlinarith [Real.sin_sq_add_cos_sq theta]
    by_cases hdisagree : (0 < Real.cos theta) ≠ (0 < Real.cos (theta - phi))
    · have hplane : polarCoord.symm (r, theta) ∈ planeEvent := by
        dsimp [planeEvent]
        rw [polarCoord_symm_apply, hsecond']
        simpa [mul_pos_iff, hr.ne', hr] using hdisagree
      have hangle : theta ∈ angularCosSignDisagreement phi := ⟨htheta, hdisagree⟩
      simp only [Set.indicator_of_mem hplane, Set.indicator_of_mem hangle, mul_one,
        smul_eq_mul]
      rw [hradius]
      rfl
    · have hplane : polarCoord.symm (r, theta) ∉ planeEvent := by
        dsimp [planeEvent]
        rw [polarCoord_symm_apply, hsecond']
        simpa [mul_pos_iff, hr.ne', hr] using hdisagree
      have hangle : theta ∉ angularCosSignDisagreement phi := by
        intro hangle
        exact hdisagree hangle.2
      have hplane' : (r * Real.cos theta, r * Real.sin theta) ∉ planeEvent := by
        simpa only [polarCoord_symm_apply] using hplane
      rw [polarCoord_symm_apply, Set.indicator_of_notMem hplane',
        Set.indicator_of_notMem hangle]
      simp
  calc
    ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) planeEvent =
        ∫⁻ z in planeEvent, ENNReal.ofReal
          ((2 * Real.pi)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2)) := by
      rw [gaussianRealProd_eq_radialDensity,
        MeasureTheory.withDensity_apply _ hplane_measurable]
    _ = ∫⁻ z, planeEvent.indicator
          (fun z ↦ ENNReal.ofReal
            ((2 * Real.pi)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2))) z := by
      rw [MeasureTheory.lintegral_indicator hplane_measurable]
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
          planeEvent.indicator
            (fun z ↦ ENNReal.ofReal
              ((2 * Real.pi)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2)))
            (polarCoord.symm p) := by
      symm
      exact lintegral_comp_polarCoord_symm _
    _ = ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          stdGaussianRadialFactor p.1 *
            (angularCosSignDisagreement phi).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 := by
      rw [polarCoord_target]
      exact MeasureTheory.setLIntegral_congr_fun
        (measurableSet_Ioi.prod measurableSet_Ioo) hpolar_point
    _ = (∫⁻ r in Set.Ioi (0 : ℝ), stdGaussianRadialFactor r) *
          ∫⁻ theta in Set.Ioo (-Real.pi) Real.pi,
            (angularCosSignDisagreement phi).indicator (fun _ ↦ (1 : ℝ≥0∞)) theta := by
      have hradial_measurable : Measurable stdGaussianRadialFactor := by
        unfold stdGaussianRadialFactor
        fun_prop
      have hangular_indicator : Measurable
          ((angularCosSignDisagreement phi).indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
        measurable_const.indicator hangle_measurable
      rw [MeasureTheory.Measure.volume_eq_prod]
      rw [MeasureTheory.setLIntegral_prod]
      · simp_rw [MeasureTheory.lintegral_const_mul _ hangular_indicator]
        rw [MeasureTheory.lintegral_mul_const _ hradial_measurable]
      · exact ((hradial_measurable.comp measurable_fst).mul
          (hangular_indicator.comp measurable_snd)).aemeasurable
    _ = (∫⁻ r in Set.Ioi (0 : ℝ), stdGaussianRadialFactor r) *
          MeasureTheory.volume (angularCosSignDisagreement phi) := by
      congr 1
      calc
        ∫⁻ theta in Set.Ioo (-Real.pi) Real.pi,
            (angularCosSignDisagreement phi).indicator (fun _ ↦ (1 : ℝ≥0∞)) theta =
            ∫⁻ theta,
              (angularCosSignDisagreement phi).indicator (fun _ ↦ (1 : ℝ≥0∞)) theta := by
          exact MeasureTheory.setLIntegral_eq_of_support_subset (by
            intro theta hsupport
            by_contra htheta
            have hangle : theta ∉ angularCosSignDisagreement phi := by
              intro hmem
              exact htheta hmem.1
            exact hsupport (Set.indicator_of_notMem hangle _))
        _ = MeasureTheory.volume (angularCosSignDisagreement phi) := by
          rw [MeasureTheory.lintegral_indicator_const hangle_measurable]
          simp
    _ = (∫⁻ r in Set.Ioi (0 : ℝ), stdGaussianRadialFactor r) *
          ENNReal.ofReal (2 * phi) := by
      have hangle_volume :
          MeasureTheory.volume (angularCosSignDisagreement phi) = ENNReal.ofReal (2 * phi) := by
        simpa only [angularCosSignDisagreement] using angularCosSignDisagreement_volume hphi
      rw [hangle_volume]
    _ = (∫⁻ r in Set.Ioi (0 : ℝ), stdGaussianRadialFactor r) *
          ENNReal.ofReal (2 * Real.arccos ρ) := by
      rfl

/-- Opposite planar Gaussian coordinates disagree in sign almost surely. -/
private lemma gaussianRealProd_oppositeSignDisagreement :
    ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))
        {z : ℝ × ℝ | (0 < z.1) ≠ (0 < -(1 : ℝ) * z.1 + Real.sqrt (1 - (-1) ^ 2) * z.2)} =
      1 := by
  have hset :
      {z : ℝ × ℝ | (0 < z.1) ≠ (0 < -(1 : ℝ) * z.1 + Real.sqrt (1 - (-1) ^ 2) * z.2)} =
        ({0} : Set ℝ)ᶜ ×ˢ Set.univ := by
    ext z
    rcases z with ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, neg_mul, one_mul, Set.mem_prod, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_univ, and_true]
    norm_num
    by_cases hzero : x = 0
    · subst x
      simp
    · rcases lt_or_gt_of_ne hzero with hneg | hpos
      · simpa [hneg, hneg.le] using hzero
      · simpa [hpos, hpos.le] using hzero
  have hvariance_ne : (1 : ℝ≥0) ≠ 0 := by norm_num
  have hnoAtoms := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := (0 : ℝ))
    (v := (1 : ℝ≥0)) hvariance_ne
  have hsingleton : ProbabilityTheory.gaussianReal 0 1 ({0} : Set ℝ) = 0 :=
    hnoAtoms.measure_singleton 0
  rw [hset, MeasureTheory.Measure.prod_prod]
  simp [MeasureTheory.measure_compl, hsingleton]

/-- The radial factor in the planar standard Gaussian has mass `(2π)⁻¹`. -/
private lemma lintegral_stdGaussianRadialFactor :
    ∫⁻ r in Set.Ioi (0 : ℝ), stdGaussianRadialFactor r =
      ENNReal.ofReal (2 * Real.pi)⁻¹ := by
  have hneg_one : (-(1 : ℝ)) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hfactor := gaussianRealProd_disagreement_eq_radial_mul_angle hneg_one
  rw [gaussianRealProd_oppositeSignDisagreement, Real.arccos_neg_one] at hfactor
  have htwo_pi_pos : 0 < 2 * Real.pi := by positivity
  have hfactor_zero : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by
    exact ENNReal.ofReal_ne_zero_iff.mpr htwo_pi_pos
  have hfactor_top : ENNReal.ofReal (2 * Real.pi) ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    ∫⁻ r in Set.Ioi (0 : ℝ), stdGaussianRadialFactor r =
        (∫⁻ r in Set.Ioi (0 : ℝ), stdGaussianRadialFactor r) *
          ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * Real.pi))⁻¹ := by
      symm
      exact ENNReal.mul_inv_cancel_right hfactor_zero hfactor_top
    _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ := by rw [← hfactor, one_mul]
    _ = ENNReal.ofReal (2 * Real.pi)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos htwo_pi_pos]

/-- The standard planar Gaussian assigns a correlated sign-disagreement cone the normalized angular
mass `arccos ρ / π`. -/
lemma gaussianRealProd_signDisagreement
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))
        {z : ℝ × ℝ |
          (0 < z.1) ≠ (0 < ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)} =
      ENNReal.ofReal (Real.arccos ρ / Real.pi) := by
  rw [gaussianRealProd_disagreement_eq_radial_mul_angle hρ,
    lintegral_stdGaussianRadialFactor]
  have hphi_nonneg : 0 ≤ Real.arccos ρ := Real.arccos_nonneg ρ
  have htwo_pi_nonneg : 0 ≤ 2 * Real.pi := by positivity
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr htwo_pi_nonneg)]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- The two-coordinate standard Gaussian has correlated sign-disagreement probability
`arccos ρ / π`. -/
private lemma stdGaussianFinTwo_signDisagreement
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).real
        {z | (0 < z 0) ≠
          (0 < ρ * z 0 + Real.sqrt (1 - ρ ^ 2) * z 1)} =
      Real.arccos ρ / Real.pi := by
  let euclideanEvent : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | (0 < z 0) ≠ (0 < ρ * z 0 + Real.sqrt (1 - ρ ^ 2) * z 1)}
  let functionEvent : Set (Fin 2 → ℝ) :=
    {z | (0 < z 0) ≠ (0 < ρ * z 0 + Real.sqrt (1 - ρ ^ 2) * z 1)}
  let productEvent : Set (ℝ × ℝ) :=
    {z | (0 < z.1) ≠ (0 < ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)}
  have heuclidean_measurable : MeasurableSet euclideanEvent := by
    dsimp [euclideanEvent]
    have hfirst : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0} := by
      exact (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).measurableSet
    have hsecond : MeasurableSet
        {z : EuclideanSpace ℝ (Fin 2) |
          0 < ρ * z 0 + Real.sqrt (1 - ρ ^ 2) * z 1} := by
      exact (isOpen_lt continuous_const
        ((EuclideanSpace.proj 0).continuous.const_mul ρ |>.add
          ((EuclideanSpace.proj 1).continuous.const_mul (Real.sqrt (1 - ρ ^ 2))))).measurableSet
    have hsymm : MeasurableSet
        (({z : EuclideanSpace ℝ (Fin 2) | 0 < z 0} \
            {z : EuclideanSpace ℝ (Fin 2) |
              0 < ρ * z 0 + Real.sqrt (1 - ρ ^ 2) * z 1}) ∪
          ({z : EuclideanSpace ℝ (Fin 2) |
              0 < ρ * z 0 + Real.sqrt (1 - ρ ^ 2) * z 1} \
            {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0})) :=
      (hfirst.diff hsecond).union (hsecond.diff hfirst)
    convert hsymm using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
    tauto
  have hproduct_measurable : MeasurableSet productEvent := by
    dsimp [productEvent]
    have hfirst : MeasurableSet {z : ℝ × ℝ | 0 < z.1} :=
      (isOpen_Ioi.preimage continuous_fst).measurableSet
    have hsecond : MeasurableSet
        {z : ℝ × ℝ | 0 < ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2} :=
      (isOpen_Ioi.preimage
        (continuous_const.mul continuous_fst |>.add
          (continuous_const.mul continuous_snd))).measurableSet
    have hsymm : MeasurableSet
        (({z : ℝ × ℝ | 0 < z.1} \
            {z : ℝ × ℝ | 0 < ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2}) ∪
          ({z : ℝ × ℝ | 0 < ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2} \
            {z : ℝ × ℝ | 0 < z.1})) :=
      (hfirst.diff hsecond).union (hsecond.diff hfirst)
    convert hsymm using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
    tauto
  have hpreimage_toLp :
      WithLp.toLp 2 ⁻¹' euclideanEvent = functionEvent := by
    ext z
    simp [euclideanEvent, functionEvent]
  have hpreimage_pair :
      MeasurableEquiv.finTwoArrow ⁻¹' productEvent = functionEvent := by
    ext z
    simp [productEvent, functionEvent, MeasurableEquiv.finTwoArrow]
  have hmeasure :
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)) euclideanEvent =
        ENNReal.ofReal (Real.arccos ρ / Real.pi) := by
    calc
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)) euclideanEvent =
          ((MeasureTheory.Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1).map
            (WithLp.toLp 2)) euclideanEvent := by
        rw [ProbabilityTheory.map_pi_eq_stdGaussian]
      _ = (MeasureTheory.Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1)
            (WithLp.toLp 2 ⁻¹' euclideanEvent) := by
        rw [MeasureTheory.Measure.map_apply]
        · fun_prop
        · exact heuclidean_measurable
      _ = (MeasureTheory.Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1)
            functionEvent := by rw [hpreimage_toLp]
      _ = (MeasureTheory.Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1)
            (MeasurableEquiv.finTwoArrow ⁻¹' productEvent) := by rw [hpreimage_pair]
      _ = ((MeasureTheory.Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1).map
            MeasurableEquiv.finTwoArrow) productEvent := by
        symm
        rw [MeasureTheory.Measure.map_apply]
        · fun_prop
        · exact hproduct_measurable
      _ = ((ProbabilityTheory.gaussianReal 0 1).prod
            (ProbabilityTheory.gaussianReal 0 1)) productEvent := by
        rw [(MeasureTheory.measurePreserving_finTwoArrow
          (ProbabilityTheory.gaussianReal 0 1)).map_eq]
      _ = ENNReal.ofReal (Real.arccos ρ / Real.pi) := by
        exact gaussianRealProd_signDisagreement hρ
  change (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)) euclideanEvent).toReal = _
  rw [hmeasure, ENNReal.toReal_ofReal]
  exact div_nonneg (Real.arccos_nonneg ρ) Real.pi_pos.le

/-- For two unit vectors, the probability that their dot products with a standard Gaussian have
different strict positivity tests is the angle between the vectors divided by `π`. -/
lemma stdGaussian_signDisagreement_eq_arccos_div_pi
    (u v : EuclideanSpace ℝ (Fin n))
    (hu : dotProduct u u = 1)
    (hv : dotProduct v v = 1) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {g | (0 < dotProduct g u) ≠ (0 < dotProduct g v)} =
      Real.arccos (dotProduct u v) / Real.pi := by
  let rho : ℝ := dotProduct u v
  let outputEvent : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | (0 < z 0) ≠ (0 < z 1)}
  let sourceEvent : Set (EuclideanSpace ℝ (Fin n)) :=
    {g | (0 < dotProduct g u) ≠ (0 < dotProduct g v)}
  let correlatedEvent : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | (0 < z 0) ≠
      (0 < rho * z 0 + Real.sqrt (1 - rho ^ 2) * z 1)}
  have houtput_measurable : MeasurableSet outputEvent := by
    dsimp [outputEvent]
    have hfirst : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0} := by
      exact (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).measurableSet
    have hsecond : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1} := by
      exact (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
    have hsymm : MeasurableSet
        (({z : EuclideanSpace ℝ (Fin 2) | 0 < z 0} \
            {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1}) ∪
          ({z : EuclideanSpace ℝ (Fin 2) | 0 < z 1} \
            {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0})) :=
      (hfirst.diff hsecond).union (hsecond.diff hfirst)
    convert hsymm using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
    tauto
  have hsource_preimage :
      stdGaussianInnerPairCLM u v ⁻¹' outputEvent = sourceEvent := by
    ext g
    simp [outputEvent, sourceEvent]
  have hcorrelated_preimage :
      stdGaussianCorrelatedPairCLM rho ⁻¹' outputEvent = correlatedEvent := by
    ext z
    simp [outputEvent, correlatedEvent]
  have hu_inner : ⟪u, u⟫_ℝ = 1 := by
    rw [PiLp.inner_apply]
    simpa [dotProduct, pow_two] using hu
  have hv_inner : ⟪v, v⟫_ℝ = 1 := by
    rw [PiLp.inner_apply]
    simpa [dotProduct, pow_two] using hv
  have hu_norm : ‖u‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hu_inner
    nlinarith [norm_nonneg u]
  have hv_norm : ‖v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hv_inner
    nlinarith [norm_nonneg v]
  have hrho : rho ∈ Set.Icc (-1 : ℝ) 1 := by
    simpa [rho, PiLp.inner_apply, dotProduct, mul_comm] using
      (real_inner_mem_Icc_of_norm_eq_one hu_norm hv_norm)
  have hlaw := stdGaussianInnerPair_map_eq_correlatedPair u v hu hv
  -- Push the measurable output event through the equal two-dimensional Gaussian laws.
  calc
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real sourceEvent =
        ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map
          (stdGaussianInnerPairCLM u v)).real outputEvent := by
      symm
      rw [MeasureTheory.map_measureReal_apply]
      · rw [hsource_preimage]
      · fun_prop
      · exact houtput_measurable
    _ = ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).map
          (stdGaussianCorrelatedPairCLM rho)).real outputEvent := by
      rw [hlaw]
    _ = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).real
          correlatedEvent := by
      rw [MeasureTheory.map_measureReal_apply]
      · rw [hcorrelated_preimage]
      · fun_prop
      · exact houtput_measurable
    _ = Real.arccos rho / Real.pi := stdGaussianFinTwo_signDisagreement hrho
    _ = Real.arccos (dotProduct u v) / Real.pi := by rfl

end ProbabilityTheory
