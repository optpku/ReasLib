/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.PosDef.Continuation
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.Coercivity
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Coercivity from Hermitian quotient matrices

Factoring the supply symbol by the squared delay norm reduces coercivity to a
bound on a two-by-two Hermitian quotient. A positive first diagonal entry and
positive determinant certify positive definiteness after subtracting the desired
margin. Multiplying back by the nonnegative factor gives the supply bound even
where the factor vanishes.

The affine interpolant of two endpoint quotients factors the symbol for the
whole parameter family. Compactness of the unit circle makes the strict bound
at the right endpoint persist uniformly a short distance beyond it.
-/

@[expose] public section

open scoped ComplexOrder Topology

namespace ADMM.UnitCircle.LowerCertificate

/-- A Hermitian quotient is defined by the real diagonal parts and the full
complex cross entry. This remains meaningful at zero frequency. -/
noncomputable def quotientMatrix (A B C : ℂ → ℂ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermitianTwoByTwo (A z).re (B z).re (C z)

/-- The matrix formed from the real diagonal parts and the complex cross
entry of the quotient functions is Hermitian at every frequency. -/
theorem quotientMatrix_isHermitian (A B C : ℂ → ℂ) (z : ℂ) :
    (quotientMatrix A B C z).IsHermitian := Matrix.isHermitian_hermitianTwoByTwo _ _ _

/-- Subtracting the fixed margin preserves the explicit Hermitian form. -/
theorem quotientMatrix_sub_scalar (A B C : ℂ → ℂ) (κ : ℝ) (z : ℂ) :
    quotientMatrix A B C z - (κ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      hermitianTwoByTwo ((A z).re - κ) ((B z).re - κ) (C z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quotientMatrix, hermitianTwoByTwo, Complex.ofReal_sub]

/-- The scalar principal-minor certificates prove positivity of the full
shifted quotient, including its zero-frequency value. -/
theorem quotientMatrix_sub_scalar_posDef (A B C : ℂ → ℂ) (κ : ℝ) (z : ℂ)
    (hfirst : 0 < (A z).re - κ)
    (hdet : 0 < ((A z).re - κ) * ((B z).re - κ) - Complex.normSq (C z)) :
    (quotientMatrix A B C z - (κ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef := by
  rw [quotientMatrix_sub_scalar]
  exact hermitianTwoByTwo_posDef hfirst hdet

/-- Positive semidefiniteness of the quotient with the fixed margin transfers
to the actual supply bound, even where the scalar factor vanishes. -/
theorem hasCoercivityBound_of_factor {ℓ : ℕ} (c : LagWeights ℓ) (γ κ : ℝ)
    (H : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hfactor : ∀ z : ℂ, ‖z‖ = 1 → supplySymbol c 1 γ z =
      (Complex.normSq (delaySymbol 1 z) : ℂ) • H z)
    (hH : ∀ z : ℂ, ‖z‖ = 1 →
      (H z - (κ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef) :
    HasCoercivityBound c γ κ := by
  intro z hz
  have h := (hH z hz).smul (Complex.zero_le_real.mpr (Complex.normSq_nonneg (delaySymbol 1 z)))
  convert! h using 1
  rw [hfactor z hz]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The three exact scalar divisions and two strict scalar tests are a
complete endpoint certificate for the actual two-by-two supply. -/
theorem hasCoercivityBound_of_entry_quotients {ℓ : ℕ} (c : LagWeights ℓ) (γ κ : ℝ)
    (A B C : ℂ → ℂ)
    (h00 : ∀ z : ℂ, ‖z‖ = 1 → supplySymbol c 1 γ z 0 0 =
      (Complex.normSq (delaySymbol 1 z) : ℂ) * A z)
    (h11 : ∀ z : ℂ, ‖z‖ = 1 → supplySymbol c 1 γ z 1 1 =
      (Complex.normSq (delaySymbol 1 z) : ℂ) * B z)
    (h01 : ∀ z : ℂ, ‖z‖ = 1 → supplySymbol c 1 γ z 0 1 =
      (Complex.normSq (delaySymbol 1 z) : ℂ) * C z)
    (hfirst : ∀ z : ℂ, ‖z‖ = 1 → 0 < (A z).re - κ)
    (hdet : ∀ z : ℂ, ‖z‖ = 1 →
      0 < ((A z).re - κ) * ((B z).re - κ) - Complex.normSq (C z)) :
    HasCoercivityBound c γ κ := by
  apply hasCoercivityBound_of_factor c γ κ (quotientMatrix A B C)
  · intro z hz
    exact (supplySymbol_isHermitian c 1 γ z).eq_smul_hermitianTwoByTwo_of_entries
      _ _ _ _ (h00 z hz) (h11 z hz) (h01 z hz)
  · intro z hz
    exact (quotientMatrix_sub_scalar_posDef A B C κ z (hfirst z hz) (hdet z hz)).posSemidef

/-- The compact unit circle is the subtype of complex numbers of norm one. -/
abbrev CircleFrequency := {z : ℂ // ‖z‖ = 1}

/-- The quotient matrix is continuous on the unit circle when its three scalar
entry functions are continuous there. -/
theorem quotientMatrix_continuous_circle (A B C : ℂ → ℂ)
    (hA : Continuous (fun z : CircleFrequency ↦ A z))
    (hB : Continuous (fun z : CircleFrequency ↦ B z))
    (hC : Continuous (fun z : CircleFrequency ↦ C z)) :
    Continuous (fun z : CircleFrequency ↦ quotientMatrix A B C z) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [quotientMatrix, hermitianTwoByTwo, Function.comp_def] using
      Complex.continuous_ofReal.comp (Complex.continuous_re.comp hA)
  · simpa [quotientMatrix, hermitianTwoByTwo] using hC
  · simpa [quotientMatrix, hermitianTwoByTwo] using hC.star
  · simpa [quotientMatrix, hermitianTwoByTwo, Function.comp_def] using
      Complex.continuous_ofReal.comp (Complex.continuous_re.comp hB)

/-- A strict quotient certificate at the lower endpoint and an earlier
coercivity bound imply the full closed interval through a strict right
continuation, with the fixed coefficient `κ` unchanged. -/
theorem interval_coercivity_of_quotient_continuation {ℓ : ℕ} (c : LagWeights ℓ)
    (κ γ₀ L U : ℝ) (hγ₀L : γ₀ < L) (hLU : L < U)
    (H : ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hH : Continuous (fun p : ℝ × CircleFrequency ↦ H p.1 p.2))
    (hHermitian : ∀ γ : ℝ, ∀ z : ℂ, ‖z‖ = 1 → (H γ z).IsHermitian)
    (hfactor : ∀ γ : ℝ, ∀ z : ℂ, ‖z‖ = 1 → supplySymbol c 1 γ z =
      (Complex.normSq (delaySymbol 1 z) : ℂ) • H γ z)
    (hstart : HasCoercivityBound c γ₀ κ)
    (hfirst : ∀ z : ℂ, ‖z‖ = 1 → 0 < ((H L z -
      (κ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0).re)
    (hdet : ∀ z : ℂ, ‖z‖ = 1 → 0 < (H L z -
      (κ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re) :
    ∃ δ : ℝ, 0 < δ ∧ L + δ < U ∧ ∀ γ : ℝ, γ₀ ≤ γ → γ ≤ L + δ →
      HasCoercivityBound c γ κ := by
  have hcircleCompact : IsCompact {z : ℂ | ‖z‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : ℂ) 1
  obtain ⟨δ, hδ, hδU, he⟩ := IsCompact.exists_shifted_posDef_on_Icc
    (Set.univ : Set CircleFrequency) (isCompact_iff_isCompact_univ.mp hcircleCompact)
    (fun p : ℝ × CircleFrequency ↦ H p.1 p.2) hH κ L U hLU
    (fun p ↦ hHermitian p.1 p.2 p.2.property)
    (fun z _ ↦ hfirst z z.property) (fun z _ ↦ hdet z z.property)
  have hfar : HasCoercivityBound c (L + δ) κ := by
    apply hasCoercivityBound_of_factor c (L + δ) κ (H (L + δ)) (hfactor (L + δ))
    intro z hz
    exact (he (L + δ) ⟨by linarith, le_rfl⟩ ⟨z, hz⟩ (Set.mem_univ _)).posSemidef
  refine ⟨δ, hδ, hδU, ?_⟩
  intro γ hγ₀ hγU
  exact hstart.on_interval hfar (by linarith) hγ₀ hγU

/-- The quotient is continued affinely in the relaxation parameter, retaining
the exact fixed endpoint quotient functions. -/
noncomputable def affineQuotientFamily (γ₀ L : ℝ)
    (H₀ HL : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (γ : ℝ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let θ := (γ - γ₀) / (L - γ₀)
  ((1 - θ : ℝ) : ℂ) • H₀ z + (θ : ℂ) • HL z

/-- At the left endpoint, the affine quotient family equals the left quotient. -/
@[simp] theorem affineQuotientFamily_left (γ₀ L : ℝ)
    (H₀ HL : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    affineQuotientFamily γ₀ L H₀ HL γ₀ z = H₀ z := by simp [affineQuotientFamily]

/-- For strictly ordered endpoints, the affine quotient family equals the right quotient at the right endpoint. -/
theorem affineQuotientFamily_right {γ₀ L : ℝ} (h : γ₀ < L)
    (H₀ HL : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    affineQuotientFamily γ₀ L H₀ HL L z = HL z := by
  simp [affineQuotientFamily, div_self (sub_pos.mpr h).ne']

/-- The affine quotient family is Hermitian at any parameter when both endpoint matrices are Hermitian at that frequency. -/
theorem affineQuotientFamily_isHermitian (γ₀ L γ : ℝ)
    (H₀ HL : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ)
    (h₀ : (H₀ z).IsHermitian) (hL : (HL z).IsHermitian) :
    (affineQuotientFamily γ₀ L H₀ HL γ z).IsHermitian := by
  apply Matrix.IsHermitian.add
  · exact h₀.smul (by simp [isSelfAdjoint_iff])
  · exact hL.smul (by simp [isSelfAdjoint_iff])

/-- Continuous endpoint quotients on the unit circle give a jointly continuous
affine family in the real parameter and the circle frequency. -/
theorem affineQuotientFamily_continuous_circle (γ₀ L : ℝ)
    (H₀ HL : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (h₀ : Continuous (fun z : CircleFrequency ↦ H₀ z))
    (hL : Continuous (fun z : CircleFrequency ↦ HL z)) :
    Continuous (fun p : ℝ × CircleFrequency ↦ affineQuotientFamily γ₀ L H₀ HL p.1 p.2) := by
  have hθ : Continuous (fun p : ℝ × CircleFrequency ↦ (p.1 - γ₀) / (L - γ₀)) :=
    (continuous_fst.sub continuous_const).div_const _
  exact ((Complex.continuous_ofReal.comp (continuous_const.sub hθ)).smul
    (h₀.comp continuous_snd)).add
    ((Complex.continuous_ofReal.comp hθ).smul (hL.comp continuous_snd))

/-- The affine dependence of the supply on the relaxation parameter transports the two exact
endpoint scalar factorizations to every real parameter, including the
right continuation beyond `L`. -/
theorem affineQuotientFamily_factor {ℓ : ℕ} (c : LagWeights ℓ)
    {γ₀ L : ℝ} (hγ₀L : γ₀ < L)
    (H₀ HL : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (h₀ : ∀ z : ℂ, ‖z‖ = 1 → supplySymbol c 1 γ₀ z =
      (Complex.normSq (delaySymbol 1 z) : ℂ) • H₀ z)
    (hL : ∀ z : ℂ, ‖z‖ = 1 → supplySymbol c 1 L z =
      (Complex.normSq (delaySymbol 1 z) : ℂ) • HL z)
    (γ : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    supplySymbol c 1 γ z = (Complex.normSq (delaySymbol 1 z) : ℂ) •
      affineQuotientFamily γ₀ L H₀ HL γ z := by
  let θ := (γ - γ₀) / (L - γ₀)
  have heq : (1 - θ) * γ₀ + θ * L = γ := by
    dsimp [θ]
    field_simp [(sub_pos.mpr hγ₀L).ne']
    ring
  have h := supplySymbol_affine c 1 γ₀ L θ z
  rw [heq] at h
  rw [h, h₀ z hz, hL z hz]
  ext i j
  simp only [affineQuotientFamily, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  dsimp [θ]
  ring

/-- Exact entry factorizations by the squared delay norm and strict shifted
principal-minor tests for continuous endpoint quotient functions imply a fixed
coercivity margin on a closed interval extending strictly past the right
endpoint and ending below the prescribed upper bound. -/
theorem interval_coercivity_of_endpoint_quotients {ℓ : ℕ} (c : LagWeights ℓ)
    (κ γ₀ L U : ℝ) (hγ₀L : γ₀ < L) (hLU : L < U)
    (A₀ B₀ C₀ AL BL CL : ℂ → ℂ)
    (hA₀ : Continuous (fun z : CircleFrequency ↦ A₀ z))
    (hB₀ : Continuous (fun z : CircleFrequency ↦ B₀ z))
    (hC₀ : Continuous (fun z : CircleFrequency ↦ C₀ z))
    (hAL : Continuous (fun z : CircleFrequency ↦ AL z))
    (hBL : Continuous (fun z : CircleFrequency ↦ BL z))
    (hCL : Continuous (fun z : CircleFrequency ↦ CL z))
    (hentries₀ : ∀ z : ℂ, ‖z‖ = 1 →
      supplySymbol c 1 γ₀ z 0 0 = (Complex.normSq (delaySymbol 1 z) : ℂ) * A₀ z ∧
      supplySymbol c 1 γ₀ z 1 1 = (Complex.normSq (delaySymbol 1 z) : ℂ) * B₀ z ∧
      supplySymbol c 1 γ₀ z 0 1 = (Complex.normSq (delaySymbol 1 z) : ℂ) * C₀ z)
    (hentriesL : ∀ z : ℂ, ‖z‖ = 1 →
      supplySymbol c 1 L z 0 0 = (Complex.normSq (delaySymbol 1 z) : ℂ) * AL z ∧
      supplySymbol c 1 L z 1 1 = (Complex.normSq (delaySymbol 1 z) : ℂ) * BL z ∧
      supplySymbol c 1 L z 0 1 = (Complex.normSq (delaySymbol 1 z) : ℂ) * CL z)
    (hfirst₀ : ∀ z : ℂ, ‖z‖ = 1 → 0 < (A₀ z).re - κ)
    (hdet₀ : ∀ z : ℂ, ‖z‖ = 1 →
      0 < ((A₀ z).re - κ) * ((B₀ z).re - κ) - Complex.normSq (C₀ z))
    (hfirstL : ∀ z : ℂ, ‖z‖ = 1 → 0 < (AL z).re - κ)
    (hdetL : ∀ z : ℂ, ‖z‖ = 1 →
      0 < ((AL z).re - κ) * ((BL z).re - κ) - Complex.normSq (CL z)) :
    ∃ δ : ℝ, 0 < δ ∧ L + δ < U ∧ ∀ γ : ℝ, γ₀ ≤ γ → γ ≤ L + δ →
      HasCoercivityBound c γ κ := by
  let H₀ := quotientMatrix A₀ B₀ C₀
  let HL := quotientMatrix AL BL CL
  have hf₀ : ∀ z : ℂ, ‖z‖ = 1 → supplySymbol c 1 γ₀ z =
      (Complex.normSq (delaySymbol 1 z) : ℂ) • H₀ z := by
    intro z hz
    exact (supplySymbol_isHermitian c 1 γ₀ z).eq_smul_hermitianTwoByTwo_of_entries
      _ _ _ _
      (hentries₀ z hz).1 (hentries₀ z hz).2.1 (hentries₀ z hz).2.2
  have hfL : ∀ z : ℂ, ‖z‖ = 1 → supplySymbol c 1 L z =
      (Complex.normSq (delaySymbol 1 z) : ℂ) • HL z := by
    intro z hz
    exact (supplySymbol_isHermitian c 1 L z).eq_smul_hermitianTwoByTwo_of_entries
      _ _ _ _
      (hentriesL z hz).1 (hentriesL z hz).2.1 (hentriesL z hz).2.2
  apply interval_coercivity_of_quotient_continuation c κ γ₀ L U hγ₀L hLU
    (affineQuotientFamily γ₀ L H₀ HL)
  · exact affineQuotientFamily_continuous_circle γ₀ L H₀ HL
      (quotientMatrix_continuous_circle A₀ B₀ C₀ hA₀ hB₀ hC₀)
      (quotientMatrix_continuous_circle AL BL CL hAL hBL hCL)
  · intro γ z _
    exact affineQuotientFamily_isHermitian γ₀ L γ H₀ HL z
      (quotientMatrix_isHermitian _ _ _ _) (quotientMatrix_isHermitian _ _ _ _)
  · exact affineQuotientFamily_factor c hγ₀L H₀ HL hf₀ hfL
  · exact hasCoercivityBound_of_entry_quotients c γ₀ κ A₀ B₀ C₀
      (fun z hz ↦ (hentries₀ z hz).1) (fun z hz ↦ (hentries₀ z hz).2.1)
      (fun z hz ↦ (hentries₀ z hz).2.2) hfirst₀ hdet₀
  · intro z hz
    rw [affineQuotientFamily_right hγ₀L, quotientMatrix_sub_scalar]
    simpa [hermitianTwoByTwo] using hfirstL z hz
  · intro z hz
    rw [affineQuotientFamily_right hγ₀L, quotientMatrix_sub_scalar, hermitianTwoByTwo_det]
    simpa only [Complex.ofReal_re] using hdetL z hz

end ADMM.UnitCircle.LowerCertificate
