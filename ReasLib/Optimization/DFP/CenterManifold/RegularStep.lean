/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.StateMap.Linearization
public import ReasLib.Optimization.DFP.TwoPhaseOrbit
public import ReasLib.Optimization.DFP.AbstractSecantStep.Wolfe
public import ReasLib.Analysis.Calculus.LocalCutoff.CenterStable
public import ReasLib.Analysis.Calculus.LocalInvariantGraph
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.GraphIterateBounds
public import ReasLib.Optimization.DFP.TwoPhaseControls.AmplitudeJet
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.CenterDisplacement
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.CenterTailUniform
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.CenterConvergence
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.AmplitudeTail
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.FrameAngleDivergence
public import ReasLib.Topology.Real.VanishingStepModulo
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointSet
public import ReasLib.LinearAlgebra.Matrix.OrthogonalTransport
public import ReasLib.Topology.Sequences.Interleave
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.StepLength
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointGradientLimit
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.PhaseRadiusApproximation
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointCorrection
import all ReasLib.Geometry.Euclidean.Plane.Rotation
import all ReasLib.LinearAlgebra.Matrix.RealSymmetric2
import all ReasLib.Optimization.DFP.SpectralRecovery
import all ReasLib.Optimization.DFP.TwoPhaseControls.FirstLeg
import all ReasLib.Optimization.DFP.TwoPhaseControls.SlowCurve
import all ReasLib.Analysis.Calculus.LocalInvariantGraph

/-!
# The separate spectral recurrence of Section 6

The regular one-step formulas below are the exact inverse DFP update in the
current eigenbasis. The two controls keep the same cycle scale while the
intermediate eigenbasis changes. The signed two-step map and its linearization
are those of `cm-two-step-map`, independently of the polar construction.

The source C⁷ graph is constructed from uniform C⁸ zero-start graph-transform
iterates and Arzelà–Ascoli. `centerProposition` includes the literal initialization,
infinite actual recurrence and inverse-cubic scale law for every sufficiently
small positive initial scale. The Section 6.3 interfaces retain the same physical
orbit, source frame first crossings, cancellation constants and limiting circle.
No polar or earlier counterexample existence theorem is used here.
-/

public section

noncomputable section

open Filter
open scoped Asymptotics EuclideanSpace Matrix Topology


namespace ReasLib.Optimization.DFP.CenterManifold



def regularDenominator (r μ : ℝ) : ℝ :=
  1 + 2 * μ * r + r ^ 2

/-- the regular inverse-metric energy
`E = pr²(r + μ)² + (1 + μr)²` in cm-regular-step. -/

def regularEnergy (p r μ : ℝ) : ℝ :=
  p * r ^ 2 * (r + μ) ^ 2 + (1 + μ * r) ^ 2

/-- the three source entries `(a₀,b₀,d₀)`
encode the next matrix as `!![a₀, r*b₀; r*b₀, d₀]`. -/

def regularEntries (p h r μ : ℝ) : ℝ × ℝ × ℝ :=
  let D := regularDenominator r μ
  let E := regularEnergy p r μ
  (h * p * r ^ 2 * (1 + μ * r) ^ 2 / E + r ^ 2 / D,
    1 / D - h * p * r * (r + μ) * (1 + μ * r) / E,
    h * p * r ^ 2 * (r + μ) ^ 2 / E + 1 / D)

/-- the exact regular updated inverse Hessian
in the incoming eigenbasis, before rotating to its new eigenbasis. -/

def regularMetric (p h r μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := regularEntries p h r μ
  !![a.1, r * a.2.1; r * a.2.1, a.2.2]

/-- the low diagonal entry of the regular matrix. -/

theorem regularMetric_low (p h r μ : ℝ) :
    regularMetric p h r μ 0 0 = (regularEntries p h r μ).1 := by
  rfl

/-- the upper off-diagonal entry of the regular matrix. -/

theorem regularMetric_upper (p h r μ : ℝ) :
    regularMetric p h r μ 0 1 = r * (regularEntries p h r μ).2.1 := by
  rfl

/-- the lower off-diagonal entry of the regular matrix. -/

theorem regularMetric_lower (p h r μ : ℝ) :
    regularMetric p h r μ 1 0 = r * (regularEntries p h r μ).2.1 := by
  rfl

/-- the high diagonal entry of the regular matrix. -/

theorem regularMetric_high (p h r μ : ℝ) :
    regularMetric p h r μ 1 1 = (regularEntries p h r μ).2.2 := by
  rfl

/-- the normalized gradient coordinates
`(q₁,q₂)` with actual incoming-frame vector `(q₁,r*q₂)`. -/

def regularGradientResiduals (p r μ τ : ℝ) : ℝ × ℝ :=
  let D := regularDenominator r μ
  (1 - τ * (p + 1) * r * (r + μ) / D,
    p - τ * (p + 1) * (1 + μ * r) / D)

/-- the actual normalized updated gradient
in the incoming eigenbasis. -/

def regularGradient (p r μ τ : ℝ) : Fin 2 → ℝ :=
  let q := regularGradientResiduals p r μ τ
  ![q.1, r * q.2]

/-- the source scalar denominator is strictly
positive whenever `|μ| < 1`. -/

theorem regularDenominator_pos (r μ : ℝ) (hμ : |μ| < 1) :
    0 < regularDenominator r μ := by
  have hμsq : μ ^ 2 < 1 := by
    nlinarith [abs_lt.mp hμ, sq_abs μ]
  unfold regularDenominator
  nlinarith [sq_nonneg (r + μ)]

/-- the source inverse-metric energy is
strictly positive for positive shape and `|μ| < 1`. -/

theorem regularEnergy_pos (p r μ : ℝ) (hp : 0 < p) (hμ : |μ| < 1) :
    0 < regularEnergy p r μ := by
  have hnonneg : 0 ≤ p * r ^ 2 * (r + μ) ^ 2 := by positivity
  by_cases hlinear : 1 + μ * r = 0
  · have hr : r ≠ 0 := by
      intro hr
      simp [hr] at hlinear
    have hrμ : r + μ ≠ 0 := by
      intro hrμ
      have hμsq : μ ^ 2 < 1 := by
        nlinarith [abs_lt.mp hμ, sq_abs μ]
      nlinarith
    unfold regularEnergy
    exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos hp (sq_pos_of_ne_zero hr)) (sq_pos_of_ne_zero hrμ))
      (sq_nonneg _)
  · unfold regularEnergy
    exact add_pos_of_nonneg_of_pos hnonneg (sq_pos_of_ne_zero hlinear)

/-- the three raw energies in cm-single-update
have the source's canceled factors in spectral coordinates. -/

theorem spectralEnergyIdentities (z : DFP.AbstractSecantStep (Fin 2))
    (p h r μ G : ℝ)
    (hH : z.inverseHessian = Matrix.diagonal ![h * p * r ^ 2, h])
    (hg : z.gradient = G • ![(1 : ℝ), p * r])
    (hA : z.secantMatrix = !![1, μ; μ, 1]) :
    z.gradient ⬝ᵥ z.preconditionedGradient = h * p * G ^ 2 * r ^ 2 * (p + 1) ∧
      z.preconditionedGradient ⬝ᵥ (z.secantMatrix *ᵥ z.preconditionedGradient) =
        h ^ 2 * p ^ 2 * G ^ 2 * r ^ 2 * regularDenominator r μ ∧
      (z.secantMatrix *ᵥ z.preconditionedGradient) ⬝ᵥ
          (z.inverseHessian *ᵥ (z.secantMatrix *ᵥ z.preconditionedGradient)) =
        h ^ 3 * p ^ 2 * G ^ 2 * r ^ 2 * regularEnergy p r μ := by
  rw [DFP.AbstractSecantStep.preconditionedGradient_def, hH, hg, hA]
  simp only [regularDenominator, regularEnergy]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · ring
  · constructor
    · ring
    · ring

/-- positivity of the actual step energies
makes every canceled spectral factor nonzero. -/

theorem spectralParameters_ne_zero (z : DFP.AbstractSecantStep (Fin 2))
    (p h r μ G : ℝ)
    (hH : z.inverseHessian = Matrix.diagonal ![h * p * r ^ 2, h])
    (hg : z.gradient = G • ![(1 : ℝ), p * r])
    (hA : z.secantMatrix = !![1, μ; μ, 1]) :
    h ≠ 0 ∧ p ≠ 0 ∧ G ≠ 0 ∧ r ≠ 0 ∧
      regularDenominator r μ ≠ 0 ∧ regularEnergy p r μ ≠ 0 := by
  obtain ⟨_, hβ, hγ⟩ := spectralEnergyIdentities z p h r μ G hH hg hA
  have hβne := z.stepLengthDenominator_ne_zero
  have hγne := ne_of_gt z.secantImageEnergy_pos
  rw [hβ] at hβne
  rw [hγ] at hγne
  have hh : h ≠ 0 := by
    intro hh
    simp [hh] at hβne
  have hp : p ≠ 0 := by
    intro hp
    simp [hp] at hβne
  have hG : G ≠ 0 := by
    intro hG
    simp [hG] at hβne
  have hr : r ≠ 0 := by
    intro hr
    simp [hr] at hβne
  exact ⟨hh, hp, hG, hr, right_ne_zero_of_mul hβne, right_ne_zero_of_mul hγne⟩

/-- cm-single-step has the exact regular
spectral displacement `−G*τ*(p+1)*r/D * (r,1)`. -/

theorem spectralDisplacement (z : DFP.AbstractSecantStep (Fin 2))
    (p h r μ G : ℝ)
    (hH : z.inverseHessian = Matrix.diagonal ![h * p * r ^ 2, h])
    (hg : z.gradient = G • ![(1 : ℝ), p * r])
    (hA : z.secantMatrix = !![1, μ; μ, 1]) :
    z.displacement = (-(G * z.tau * (p + 1) * r / regularDenominator r μ)) •
      ![r, (1 : ℝ)] := by
  obtain ⟨hδ, hβ, _⟩ := spectralEnergyIdentities z p h r μ G hH hg hA
  obtain ⟨hh, hp, hG, hr, hD, _⟩ :=
    spectralParameters_ne_zero z p h r μ G hH hg hA
  rw [DFP.AbstractSecantStep.preconditionedGradient_def] at hδ hβ
  rw [z.displacement_def, z.stepLength_def, hδ, hβ,
    z.preconditionedGradient_def, hH, hg]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hh, hp, hG, hr, hD]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hh, hp, hG, hr, hD]

/-- the exact next gradient is the source
regular `(q₁,r*q₂)` vector, multiplied by its incoming amplitude. -/

theorem spectralGradientUpdate (z : DFP.AbstractSecantStep (Fin 2))
    (p h r μ G : ℝ)
    (hH : z.inverseHessian = Matrix.diagonal ![h * p * r ^ 2, h])
    (hg : z.gradient = G • ![(1 : ℝ), p * r])
    (hA : z.secantMatrix = !![1, μ; μ, 1]) :
    z.nextGradient = G • regularGradient p r μ z.tau := by
  rw [z.nextGradient_def, z.gradientChange_def,
    spectralDisplacement z p h r μ G hH hg hA, hA, hg]
  unfold regularGradient regularGradientResiduals
  ext i
  fin_cases i
  · simp
    ring
  · simp
    ring

/-- the source entries of cm-regular-step are
the actual inverse DFP matrix, without a remaining singular power of `r`. -/

theorem spectralMetricUpdate (z : DFP.AbstractSecantStep (Fin 2))
    (p h r μ G : ℝ)
    (hH : z.inverseHessian = Matrix.diagonal ![h * p * r ^ 2, h])
    (hg : z.gradient = G • ![(1 : ℝ), p * r])
    (hA : z.secantMatrix = !![1, μ; μ, 1]) :
    z.nextInverseHessian = regularMetric p h r μ := by
  obtain ⟨hh, hp, hG, hr, hD, hE⟩ :=
    spectralParameters_ne_zero z p h r μ G hH hg hA
  have hgCoord : z.gradient = ![G, G * (p * r)] := by
    rw [hg]
    ext i
    fin_cases i
    · simp
    · simp
  have hβ :
      (h * p * r ^ 2 * G) * (1 * (h * p * r ^ 2 * G) + μ * (h * (G * (p * r)))) +
        (h * (G * (p * r))) * (μ * (h * p * r ^ 2 * G) + 1 * (h * (G * (p * r)))) =
      h ^ 2 * p ^ 2 * G ^ 2 * r ^ 2 * regularDenominator r μ := by
    simp only [regularDenominator]
    ring
  have hγ :
      (h * p * r ^ 2) * (1 * (h * p * r ^ 2 * G) + μ * (h * (G * (p * r)))) ^ 2 +
        h * (μ * (h * p * r ^ 2 * G) + 1 * (h * (G * (p * r)))) ^ 2 =
      h ^ 3 * p ^ 2 * G ^ 2 * r ^ 2 * regularEnergy p r μ := by
    simp only [regularEnergy]
    ring
  rw [z.nextInverseHessian_eigenframe (h * p * r ^ 2) h G (G * (p * r))
    1 μ 1 hH hgCoord hA, hβ, hγ]
  apply Matrix.ext
  intro i j
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl
  · rcases hj with rfl | rfl
    · simp only [regularMetric_low, regularEntries, Matrix.of_apply, Matrix.cons_val_zero]
      field_simp [hh, hp, hG, hr, hD, hE]
      simp only [regularDenominator, regularEnergy]
      ring
    · simp only [regularMetric_upper, regularEntries, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hh, hp, hG, hr, hD, hE]
      ring
  · rcases hj with rfl | rfl
    · simp only [regularMetric_lower, regularEntries, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hh, hp, hG, hr, hD, hE]
      ring
    · simp only [regularMetric_high, regularEntries, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hh, hp, hG, hr, hD, hE]
      simp only [regularDenominator, regularEnergy]
      ring

/-- the determinant of the regular updated
matrix is exactly `h*p*r²*D/E`, as in cm-regular-step. -/

theorem regularMetric_det (p h r μ : ℝ)
    (hD : regularDenominator r μ ≠ 0) (hE : regularEnergy p r μ ≠ 0) :
    (regularMetric p h r μ).det =
      h * p * r ^ 2 * regularDenominator r μ / regularEnergy p r μ := by
  rw [Matrix.det_fin_two, regularMetric_low, regularMetric_high,
    regularMetric_upper, regularMetric_lower]
  dsimp only [regularEntries]
  field_simp [hD, hE]
  simp only [regularDenominator, regularEnergy]
  ring

/-- the nonsingular source step extends at
`r = 0` to the matrix `diag(0,1)`. -/

theorem regularMetric_zero (p h μ : ℝ) :
    regularMetric p h 0 μ = Matrix.diagonal ![(0 : ℝ), 1] := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [regularMetric, regularEntries, regularDenominator, regularEnergy]
    · simp [regularMetric, regularEntries, regularDenominator, regularEnergy]
  · fin_cases j
    · simp [regularMetric, regularEntries, regularDenominator, regularEnergy]
    · simp [regularMetric, regularEntries, regularDenominator, regularEnergy]

/-- the source high eigenvalue and removable
low factor `(ℓ,λ)` in cm-regular-step. -/

def regularSpectrum (p h r μ : ℝ) : ℝ × ℝ :=
  let a := regularEntries p h r μ
  let highValue := RealSymmetric2.high a.1 (r * a.2.1) a.2.2
  (h * p * regularDenominator r μ / (regularEnergy p r μ * highValue), highValue)

/-- the source rotated numerators `(X,Y)`
and normalization `N`, with `c₀ = d₀ − r²ℓ`. -/

def regularRotatedData (p h r μ τ : ℝ) : (ℝ × ℝ) × ℝ :=
  let a := regularEntries p h r μ
  let spectrum := regularSpectrum p h r μ
  let q := regularGradientResiduals p r μ τ
  let c := a.2.2 - r ^ 2 * spectrum.1
  ((c * q.1 - r ^ 2 * a.2.1 * q.2, a.2.1 * q.1 + c * q.2),
    Real.sqrt (c ^ 2 + r ^ 2 * a.2.1 ^ 2))

/-- the exact regular map stores
`(rnew/r,pnew,hnew,Gnew/G)` from cm-regular-step. -/

def regularStep (p h r μ τ : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let spectrum := regularSpectrum p h r μ
  let rotated := regularRotatedData p h r μ τ
  (spectrum.1 * rotated.1.1 / (spectrum.2 * rotated.1.2),
    spectrum.2 * rotated.1.2 ^ 2 / (spectrum.1 * rotated.1.1 ^ 2),
    spectrum.2, rotated.1.1 / rotated.2)

/-- the source entries at zero radius are
`(a₀,b₀,d₀) = (0,1,1)`. -/

theorem regularEntries_zero (p h μ : ℝ) : regularEntries p h 0 μ = (0, 1, 1) := by
  simp [regularEntries, regularDenominator, regularEnergy]

/-- the removable spectrum at zero radius
is `(ℓ,λ) = (hp,1)`. -/

theorem regularSpectrum_zero (p h μ : ℝ) : regularSpectrum p h 0 μ = (h * p, 1) := by
  simp [regularSpectrum, regularEntries_zero, regularDenominator, regularEnergy,
    RealSymmetric2.high_apply, RealSymmetric2.gap_apply]

/-- at zero radius `X=N=1` and
`Y=(1−τ)(p+1)`. -/

theorem regularRotatedData_zero (p h μ τ : ℝ) :
    regularRotatedData p h 0 μ τ = ((1, (1 - τ) * (p + 1)), 1) := by
  simp [regularRotatedData, regularEntries_zero, regularSpectrum_zero,
    regularGradientResiduals, regularDenominator]
  ring

/-- the regular zero-radius step retains
its nontrivial radius multiplier and shape coordinate. -/

theorem regularStep_zero (p h μ τ : ℝ) :
    regularStep p h 0 μ τ =
      (h * p / ((1 - τ) * (p + 1)), ((1 - τ) * (p + 1)) ^ 2 / (h * p), 1, 1) := by
  simp [regularStep, regularSpectrum_zero, regularRotatedData_zero]

/-- the two exact limiting stages have the
source alternating shape cycle `2 ↦ 1/2 ↦ 2` and radius factors `2`, `1/2`. -/

theorem limitingAlternatingCycle :
    regularStep 2 1 0 0 (2 / 3) = (2, 1 / 2, 1, 1) ∧
      regularStep (1 / 2) 1 0 0 (1 / 3) = (1 / 2, 2, 1, 1) := by
  rw [regularStep_zero, regularStep_zero]
  norm_num

/-- the removable low factor reconstructs
the actual lower eigenvalue of the regular updated matrix. -/

theorem regularSpectrum_low (p h r μ : ℝ)
    (hD : regularDenominator r μ ≠ 0) (hE : regularEnergy p r μ ≠ 0)
    (hhigh : RealSymmetric2.high (regularEntries p h r μ).1
      (r * (regularEntries p h r μ).2.1) (regularEntries p h r μ).2.2 ≠ 0) :
    r ^ 2 * (regularSpectrum p h r μ).1 =
      RealSymmetric2.low (regularEntries p h r μ).1
        (r * (regularEntries p h r μ).2.1) (regularEntries p h r μ).2.2 := by
  have hdet := regularMetric_det p h r μ hD hE
  rw [Matrix.det_fin_two, regularMetric_low, regularMetric_high,
    regularMetric_upper, regularMetric_lower] at hdet
  rw [RealSymmetric2.low_eq_det_div_high_of_ne _ _ _ hhigh]
  unfold regularSpectrum
  dsimp only
  rw [← pow_two] at hdet
  rw [hdet]
  field_simp

/-- the oriented frame in cm-regular-step
has columns `(c₀,−rb₀)/N` and `(rb₀,c₀)/N`. -/

def regularFrame (p h r μ τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := regularEntries p h r μ
  let c := a.2.2 - r ^ 2 * (regularSpectrum p h r μ).1
  (regularRotatedData p h r μ τ).2⁻¹ • !![c, r * a.2.1; -(r * a.2.1), c]

/-- rotation into the new source frame
sends the actual normalized gradient to `(X,rY)/N`. -/

theorem regularFrame_gradient (p h r μ τ : ℝ) :
    (regularFrame p h r μ τ).transpose *ᵥ regularGradient p r μ τ =
      ![(regularRotatedData p h r μ τ).1.1 / (regularRotatedData p h r μ τ).2,
        r * (regularRotatedData p h r μ τ).1.2 / (regularRotatedData p h r μ τ).2] := by
  unfold regularFrame regularGradient regularRotatedData
  ext i
  fin_cases i
  · simp [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, div_eq_mul_inv]
    ring
  · simp [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, div_eq_mul_inv]
    ring

/-- the source normalization `N` is the
normalization of the actual lower-eigenvector branch. -/

theorem regularNormalizer_eq_lowDenom (p h r μ τ : ℝ)
    (hD : regularDenominator r μ ≠ 0) (hE : regularEnergy p r μ ≠ 0)
    (hhigh : RealSymmetric2.high (regularEntries p h r μ).1
      (r * (regularEntries p h r μ).2.1) (regularEntries p h r μ).2.2 ≠ 0) :
    (regularRotatedData p h r μ τ).2 =
      RealSymmetric2.lowDenom (regularEntries p h r μ).1
        (r * (regularEntries p h r μ).2.1) (regularEntries p h r μ).2.2 := by
  rw [RealSymmetric2.lowDenom_apply, ← regularSpectrum_low p h r μ hD hE hhigh]
  unfold regularRotatedData
  dsimp only
  congr 1
  ring

/-- the source frame is precisely the
canonical oriented eigenframe of the actual regular updated matrix. -/

theorem regularFrame_eq_lowEigenframe (p h r μ τ : ℝ)
    (hD : regularDenominator r μ ≠ 0) (hE : regularEnergy p r μ ≠ 0)
    (hhigh : RealSymmetric2.high (regularEntries p h r μ).1
      (r * (regularEntries p h r μ).2.1) (regularEntries p h r μ).2.2 ≠ 0) :
    regularFrame p h r μ τ = EuclideanPlane.frame
      (RealSymmetric2.lowVector (regularEntries p h r μ).1
        (r * (regularEntries p h r μ).2.1) (regularEntries p h r μ).2.2) := by
  have hlow := regularSpectrum_low p h r μ hD hE hhigh
  have hnormal := regularNormalizer_eq_lowDenom p h r μ τ hD hE hhigh
  rw [RealSymmetric2.lowVector_apply]
  unfold RealSymmetric2.lowRaw
  unfold regularFrame
  dsimp only
  rw [hnormal]
  apply Matrix.ext
  intro i j
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl
  · rcases hj with rfl | rfl
    · simp [EuclideanPlane.frame, EuclideanPlane.perp_apply, ← hlow]
    · simp [EuclideanPlane.frame, EuclideanPlane.perp_apply, ← hlow]
  · rcases hj with rfl | rfl
    · simp [EuclideanPlane.frame, EuclideanPlane.perp_apply, ← hlow]
    · simp [EuclideanPlane.frame, EuclideanPlane.perp_apply, ← hlow]

/-- wherever `N` is nonzero, the source
regular frame is positively oriented orthogonal. -/

theorem regularFrame_oriented (p h r μ τ : ℝ)
    (hD : regularDenominator r μ ≠ 0) (hE : regularEnergy p r μ ≠ 0)
    (hhigh : RealSymmetric2.high (regularEntries p h r μ).1
      (r * (regularEntries p h r μ).2.1) (regularEntries p h r μ).2.2 ≠ 0)
    (hN : (regularRotatedData p h r μ τ).2 ≠ 0) :
    regularFrame p h r μ τ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [regularFrame_eq_lowEigenframe p h r μ τ hD hE hhigh]
  rw [regularNormalizer_eq_lowDenom p h r μ τ hD hE hhigh] at hN
  exact RealSymmetric2.frame_mem_specialOrthogonalGroup_of_lowDenom_ne_zero _ _ _ hN

/-- the source radius, shape, and amplitude
formulas are exactly spectral recovery from `(r²ℓ,λ)` and `(GX,GrY)/N`. -/

theorem regularStep_spectralRecovery (p h r μ τ G : ℝ)
    (hr : r ≠ 0) (hG : G ≠ 0)
    (hN : (regularRotatedData p h r μ τ).2 ≠ 0)
    (hX : (regularRotatedData p h r μ τ).1.1 ≠ 0)
    (hY : (regularRotatedData p h r μ τ).1.2 ≠ 0)
    (hL : (regularSpectrum p h r μ).1 ≠ 0)
    (hH : (regularSpectrum p h r μ).2 ≠ 0) :
    CycleBoundaryState.recoveryRadius
        (r ^ 2 * (regularSpectrum p h r μ).1) (regularSpectrum p h r μ).2
        (G * (regularRotatedData p h r μ τ).1.1 / (regularRotatedData p h r μ τ).2)
        (G * r * (regularRotatedData p h r μ τ).1.2 /
          (regularRotatedData p h r μ τ).2) = r * (regularStep p h r μ τ).1 ∧
      CycleBoundaryState.recoveryShape
        (r ^ 2 * (regularSpectrum p h r μ).1) (regularSpectrum p h r μ).2
        (G * (regularRotatedData p h r μ τ).1.1 / (regularRotatedData p h r μ τ).2)
        (G * r * (regularRotatedData p h r μ τ).1.2 /
          (regularRotatedData p h r μ τ).2) = (regularStep p h r μ τ).2.1 := by
  unfold CycleBoundaryState.recoveryRadius CycleBoundaryState.recoveryShape
  dsimp only [regularStep]
  constructor
  · field_simp [hr, hG, hN, hX, hY, hL, hH]
  · field_simp [hr, hG, hN, hX, hY, hL, hH]

/-- the exact one-step center change
`Cnew − C = s − y` is the source vector in cm-center-step. -/

theorem spectralCenterDisplacement (z : DFP.AbstractSecantStep (Fin 2))
    (p h r μ G : ℝ)
    (hH : z.inverseHessian = Matrix.diagonal ![h * p * r ^ 2, h])
    (hg : z.gradient = G • ![(1 : ℝ), p * r])
    (hA : z.secantMatrix = !![1, μ; μ, 1]) :
    z.displacement - z.gradientChange =
      (G * z.tau * (p + 1) * μ * r / regularDenominator r μ) • ![(1 : ℝ), r] := by
  rw [z.gradientChange_def, spectralDisplacement z p h r μ G hH hg hA, hA]
  ext i
  fin_cases i
  · simp
    ring
  · simp
    ring

/-- the exact scalar curvature ratio of a
source secant step is `1−τ` for `τ ≤ 1`, before specifying an objective function. -/

theorem oneStepCurvatureRatio {ι : Type*} [Fintype ι]
    (z : DFP.AbstractSecantStep ι) (hτ : z.tau ≤ 1) :
    |z.nextGradient ⬝ᵥ z.displacement| / |z.gradient ⬝ᵥ z.displacement| = 1 - z.tau := by
  have hpair := z.nextSlope_eq
  rw [DFP.AbstractSecantStep.nextSlope_def, DFP.AbstractSecantStep.slope_def] at hpair
  have hdecrease := z.predictedDecrease_pos
  rw [DFP.AbstractSecantStep.predictedDecrease_def] at hdecrease
  have hnonzero : z.gradient ⬝ᵥ z.displacement ≠ 0 := ne_of_lt (neg_pos.mp hdecrease)
  rw [hpair, abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ), mul_div_assoc,
    div_self (abs_ne_zero.mpr hnonzero), mul_one]

end ReasLib.Optimization.DFP.CenterManifold
