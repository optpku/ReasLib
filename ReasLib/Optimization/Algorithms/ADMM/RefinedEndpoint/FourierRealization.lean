/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.Real
public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle.Fourier
public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint
public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.RationalData
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.NormNum

/-!
# Fourier realization of the period-1024 ADMM data

The first image and the scaled multiplier are represented in 75 complex coordinates,
viewed as a real inner product space. Each coordinate is a rational complex amplitude
times a cyclic character, normalized by the square root of its Fourier multiplicity
divided by 1024. Advancing the phase applies a common orthogonal map to both
families, and the resulting real Gram matrix is positive semidefinite.

Strict phase-zero supports for both blocks and a nonzero multiplier displacement
suffice to place the uniform convergence endpoint strictly below the upper test factor.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ConsensusADMM.RefinedEndpoint.Period1024

noncomputable section

/-- The cyclic phase group for the period-1024 Fourier data. -/
abbrev Phase := ZMod ADMM.RefinedEndpoint.Data.period
/-- The indices of the 75 ordered Fourier coordinate planes. -/
abbrev Coordinate := Fin 75
/-- The complex Euclidean space of the 75 Fourier coordinates, also viewed as a real inner product space. -/
abbrev Ambient := EuclideanSpace ℂ Coordinate

/-- The period of the Fourier data is nonzero. -/
instance period_neZero : NeZero ADMM.RefinedEndpoint.Data.period := ⟨by decide⟩

/-- The Fourier factor at position `h` in the ordered table of 75 records. -/
def factor (h : Coordinate) : ADMM.RefinedEndpoint.Data.FourierFactor :=
  ADMM.RefinedEndpoint.Data.fourierFactors.get
    ⟨h.val, by simpa only [ADMM.RefinedEndpoint.Data.fourierFactors_length] using h.isLt⟩

/-- The factor lookup always returns one of the original 75 records. -/
theorem factor_mem (h : Coordinate) : factor h ∈ ADMM.RefinedEndpoint.Data.fourierFactors :=
  List.get_mem _ _

/-- The positive Fourier mode attached to a coordinate plane. -/
def mode (h : Coordinate) : ℕ := (factor h).mode

/-- Every coordinate mode lies between one and the Nyquist mode, inclusively. -/
theorem mode_in_range (h : Coordinate) :
    1 ≤ mode h ∧ mode h ≤ ADMM.RefinedEndpoint.Data.period / 2 := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp ADMM.RefinedEndpoint.Data.fourierFactors_in_range)
      (factor h) (factor_mem h))

/-- The Nyquist plane has multiplicity one, and the other planes have multiplicity two. -/
def multiplicity (h : Coordinate) : ℝ :=
  if mode h = ADMM.RefinedEndpoint.Data.period / 2 then 1 else 2

/-- The Fourier multiplicity of each coordinate is strictly positive. -/
theorem multiplicity_pos (h : Coordinate) : 0 < multiplicity h := by
  unfold multiplicity
  split <;> norm_num

/-- The Fourier normalization `sqrt(m_j/N)` for coordinate multiplicity `m_j` and period `N`. -/
def normalization (h : Coordinate) : ℝ :=
  Real.sqrt (multiplicity h / ADMM.RefinedEndpoint.Data.period)

/-- The square-root normalization of each Fourier coordinate is strictly positive. -/
theorem normalization_pos (h : Coordinate) : 0 < normalization h := by
  apply Real.sqrt_pos.2
  exact div_pos (multiplicity_pos h) (by norm_num [ADMM.RefinedEndpoint.Data.period])

/-- The square of each coordinate normalization is its multiplicity divided by the period. -/
theorem normalization_sq (h : Coordinate) :
    normalization h ^ 2 = multiplicity h / ADMM.RefinedEndpoint.Data.period := by
  exact Real.sq_sqrt (le_of_lt (div_pos (multiplicity_pos h)
    (by norm_num [ADMM.RefinedEndpoint.Data.period])))

/-- The first rational complex coefficient, with the common integer denominator. -/
def etaCoefficient (h : Coordinate) : ℂ :=
  ((factor h).etaRe + Complex.I * (factor h).etaIm) /
    ADMM.RefinedEndpoint.Data.denominator

/-- The scaled-multiplier rational complex coefficient with the same denominator. -/
def multiplierCoefficient (h : Coordinate) : ℂ :=
  ((factor h).wRe + Complex.I * (factor h).wIm) /
    ADMM.RefinedEndpoint.Data.denominator

/-- The real part of the first coefficient is its table numerator divided by the common denominator. -/
@[simp] theorem etaCoefficient_re (h : Coordinate) :
    (etaCoefficient h).re =
      ((factor h).etaRe : ℝ) / ADMM.RefinedEndpoint.Data.denominator := by
  simp [etaCoefficient]

/-- The imaginary part of the first coefficient is its table numerator divided by the common denominator. -/
@[simp] theorem etaCoefficient_im (h : Coordinate) :
    (etaCoefficient h).im =
      ((factor h).etaIm : ℝ) / ADMM.RefinedEndpoint.Data.denominator := by
  simp [etaCoefficient]

/-- The real part of the multiplier coefficient is its table numerator divided by the common denominator. -/
@[simp] theorem multiplierCoefficient_re (h : Coordinate) :
    (multiplierCoefficient h).re = ((factor h).wRe : ℝ) / ADMM.RefinedEndpoint.Data.denominator := by
  simp [multiplierCoefficient]

/-- The imaginary part of the multiplier coefficient is its table numerator divided by the common denominator. -/
@[simp] theorem multiplierCoefficient_im (h : Coordinate) :
    (multiplierCoefficient h).im = ((factor h).wIm : ℝ) / ADMM.RefinedEndpoint.Data.denominator := by
  simp [multiplierCoefficient]

/-- The first complex coefficient multiplied by the coordinate's real Fourier normalization. -/
def etaAmplitude (h : Coordinate) : ℂ := (normalization h : ℂ) * etaCoefficient h

/-- The scaled-multiplier coefficient multiplied by the coordinate's real Fourier normalization. -/
def multiplierAmplitude (h : Coordinate) : ℂ :=
  (normalization h : ℂ) * multiplierCoefficient h

/-- The root-of-unity phase given by applying the standard character
`ZMod 1024 → ℝ/ℤ → Circle` to the product of the mode and the cyclic index. -/
def phase (h : Coordinate) (i : Phase) : ℂ :=
  AddCircle.toCircle (ZMod.toAddCircle ((mode h : Phase) * i))

/-- Every concrete phase factor has unit norm. -/
theorem phase_norm (h : Coordinate) (i : Phase) : ‖phase h i‖ = 1 := by
  exact Circle.norm_coe _

/-- Adding cyclic indices multiplies their phase factors in each coordinate. -/
theorem phase_add (h : Coordinate) (i j : Phase) :
    phase h (i + j) = phase h i * phase h j := by
  simp only [phase, mul_add, map_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- The common character reduces every Gram product to one cyclic displacement. -/
theorem phase_mul_star (h : Coordinate) (i j : Phase) :
    phase h j * star (phase h i) = phase h (j - i) := by
  have hunit : phase h i * star (phase h i) = 1 := by
    rw [Complex.star_def, Complex.mul_conj]
    simp only [Complex.normSq_eq_norm_sq, phase_norm, one_pow, Complex.ofReal_one]
  calc
    phase h j * star (phase h i) =
        (phase h (j - i) * phase h i) * star (phase h i) := by
      rw [← phase_add, sub_add_cancel]
    _ = phase h (j - i) := by rw [mul_assoc, hunit, mul_one]

/-- The true roots of unity satisfy the cyclic successor law exactly. -/
theorem phase_succ (h : Coordinate) (i : Phase) :
    phase h (i + 1) = phase h 1 * phase h i := by
  simp only [phase, mul_add, map_add, AddCircle.toCircle_add, Circle.coe_mul]
  exact mul_comm _ _

/-- The phase factor in every coordinate equals one at the zero cyclic index. -/
@[simp]
theorem phase_zero (h : Coordinate) : phase h 0 = 1 := by
  simp [phase]

/-- At a natural phase index, the character is the positive-sign exponential Fourier factor. -/
theorem phase_natCast (h : Coordinate) (k : ℕ) :
    phase h (k : Phase) =
      Complex.exp (2 * Real.pi * Complex.I * (mode h * k : ℕ) /
        ADMM.RefinedEndpoint.Data.period) := by
  unfold phase
  rw [← Nat.cast_mul]
  exact ZMod.toCircle_natCast (N := ADMM.RefinedEndpoint.Data.period) (mode h * k)

/-- The first Fourier image family in 75 complex coordinate planes, viewed as a real space. -/
def eta : Phase → Ambient := fourierFamily phase etaAmplitude

/-- The Fourier family of scaled multipliers in the same real coordinate space. -/
def scaledMultiplier : Phase → Ambient := fourierFamily phase multiplierAmplitude

/-- The first image family at each coordinate is the phase factor times the normalized first coefficient. -/
@[simp]
theorem eta_apply (i : Phase) (h : Coordinate) :
    eta i h = phase h i * ((normalization h : ℂ) * etaCoefficient h) := rfl

/-- The scaled-multiplier family at each coordinate is the phase factor times the normalized multiplier coefficient. -/
@[simp]
theorem scaledMultiplier_apply (i : Phase) (h : Coordinate) :
    scaledMultiplier i h =
      phase h i * ((normalization h : ℂ) * multiplierCoefficient h) := rfl

/-- One real orthogonal map advances the concrete 1024-phase data. -/
theorem hasOrthogonalCyclicSymmetry :
    ProjectionCycle.HasOrthogonalCyclicSymmetry eta scaledMultiplier := by
  exact fourierFamily_hasOrthogonalCyclicSymmetry phase
    (fun h ↦ phase_norm h 1) phase_succ etaAmplitude multiplierAmplitude

/-- The actual Fourier data has a positive-semidefinite real Gram matrix. -/
theorem gram_posSemidef :
    (Matrix.gram ℝ (fun p : Fin 2 × Phase ↦
      if p.1 = 0 then eta p.2 else scaledMultiplier p.2)).PosSemidef := by
  exact fourier_gram_posSemidef phase etaAmplitude multiplierAmplitude

/-- Strict phase-zero supports for both Fourier families at the upper test factor, together
with positive squared multiplier displacement at phase zero, give a strict upper bound on
the uniform ADMM convergence endpoint. -/
theorem endpoint_lt_upper_of_supports
    (hfirst : ZeroPhaseStrictSupports (imageVertex eta scaledMultiplier)
      (firstSupportNormal ADMM.RefinedEndpoint.upper eta scaledMultiplier))
    (hsecond : ZeroPhaseStrictSupports eta
      (secondSupportNormal ADMM.RefinedEndpoint.upper scaledMultiplier))
    (hresidual : 0 < ‖displacement scaledMultiplier 0‖ ^ 2) :
    ADMM.uniformConvergenceEndpoint < ADMM.RefinedEndpoint.upper := by
  apply endpoint_lt_of_scaled_zeroPhase _ eta scaledMultiplier
    (by norm_num [ADMM.RefinedEndpoint.Data.period])
    (ADMM.RefinedEndpoint.lower_pos.trans ADMM.RefinedEndpoint.lower_lt_upper)
    ADMM.RefinedEndpoint.upper_lt_two hasOrthogonalCyclicSymmetry hfirst hsecond hresidual

end

end ConsensusADMM.RefinedEndpoint.Period1024
