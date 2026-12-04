/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Matrix.Order
public import ReasLib.LinearAlgebra.Matrix.PosDef.Sylvester
public import ReasLib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Positivity

/-!
# Positive definiteness and lower bounds

A positive scalar multiple of the identity gives a sufficient Loewner lower bound
for a real matrix to be positive definite. For a real Hermitian matrix, a uniformly
positive lower bound on its quadratic form also suffices. Conversely, the quadratic
form of a positive definite real matrix bounds the square of the finite-product norm
by a uniform positive factor. A separate estimate shows that a complex Hermitian
two-by-two matrix with entries bounded in norm by `B > 0` becomes positive definite
after a shift by `4 B` times the identity.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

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

/-- A positive-definite real matrix bounds the square of the finite-product norm
by its quadratic form, up to a uniform positive factor. -/
theorem exists_pos_quadraticForm_lowerBound {n : ℕ} {Q : positiveDefiniteMatrices n} :
    ∃ γ > 0, ∀ d : Fin n → ℝ, γ * ‖d‖ ^ (2 : ℕ) ≤ dotProduct d (Q *ᵥ d) := by
  -- Normalizing any nonzero direction gives a point on the unit sphere.
  have normalize_mem_sphere (d : Fin n → ℝ) (hd : d ≠ 0) :
      (‖d‖)⁻¹ • d ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    have hnorm : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    simp [norm_smul, hnorm]
  by_cases hsphere_nonempty : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty
  · let φ : (Fin n → ℝ) → ℝ := fun d ↦ dotProduct d (Q *ᵥ d)
    have hφ_cont : Continuous φ := by
      -- The quadratic form is continuous because it is bilinear in the vector argument.
      dsimp [φ]
      exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    obtain ⟨u, hu_sphere, hu_min⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hsphere_nonempty hφ_cont.continuousOn
    let γ : ℝ := φ u
    have hu_ne : u ≠ 0 := by
      -- A point on the unit sphere cannot be the zero vector.
      rw [Metric.mem_sphere, dist_eq_norm] at hu_sphere
      have hu_norm : ‖u‖ = 1 := by simpa using hu_sphere
      exact norm_ne_zero_iff.mp (hu_norm.symm ▸ one_ne_zero)
    have hγ_pos : 0 < γ := by
      -- Positive definiteness makes the quadratic form strictly positive on the unit sphere.
      dsimp [γ, φ]
      simpa using Q.2.dotProduct_mulVec_pos hu_ne
    refine ⟨γ, hγ_pos, ?_⟩
    intro d
    by_cases hd : d = 0
    · -- The zero direction satisfies the coercive lower bound trivially.
      simp [hd]
    · have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
      let u' : Fin n → ℝ := (‖d‖)⁻¹ • d
      have hu'_sphere : u' ∈ Metric.sphere (0 : Fin n → ℝ) 1 :=
        normalize_mem_sphere d hd
      have hmin :
          γ ≤ φ u' := by
        -- The unit-sphere minimum bounds the normalized direction from below.
        exact (isMinOn_iff.mp hu_min) u' hu'_sphere
      have hscale :
          φ u' = (‖d‖)⁻¹ * (‖d‖)⁻¹ * φ d := by
        -- Normalization factors out two copies of `‖d‖⁻¹` from the quadratic form.
        dsimp [φ, u']
        simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, mul_assoc]
      have hbound :
          γ ≤ (‖d‖)⁻¹ * (‖d‖)⁻¹ * φ d := by
        rw [hscale] at hmin
        exact hmin
      have hbound' :
          γ * ‖d‖ ^ (2 : ℕ) ≤ φ d := by
        have hd_norm_ne : ‖d‖ ≠ 0 := ne_of_gt hd_norm_pos
        rw [show ‖d‖ ^ (2 : ℕ) = ‖d‖ * ‖d‖ by ring]
        have hmul :
            γ * (‖d‖ * ‖d‖) ≤ ((‖d‖)⁻¹ * (‖d‖)⁻¹ * φ d) * (‖d‖ * ‖d‖) := by
          exact mul_le_mul_of_nonneg_right hbound (by positivity)
        have hright :
            ((‖d‖)⁻¹ * (‖d‖)⁻¹ * φ d) * (‖d‖ * ‖d‖) = φ d := by
          field_simp [hd_norm_ne]
        simpa [φ, hright] using hmul
      simpa [γ, φ] using hbound'
  · refine ⟨1, zero_lt_one, ?_⟩
    intro d
    have hd : d = 0 := by
      by_contra hne
      exact hsphere_nonempty ⟨(‖d‖)⁻¹ • d, normalize_mem_sphere d hne⟩
    simp [hd]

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
