/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseControls/PhysicalDrift/PhysicalDriftSourceAssembly.lean
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawFrameGerm
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.SecondGradientCoordinates
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.ObservableGerms
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.CenterDrift
import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.ObservableGermTransport

/-!
# Assembled physical drift estimates

A physical drift certificate combines an amplitude path, a raw frame
slope factor, and a center residual certificate on the mixed parameter
set. It gives a quadratic amplitude-ratio germ with zero linear term,
a frame-angle germ with slope `-3`, and a uniform bound on the center
residual by the absolute control scale times the cube of the absolute
radius. The assembly lemmas also accept raw or projection domain covers
near zero radius.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace DFP.TwoLeg.Mixed

/-- A physical drift certificate bundles an amplitude path and a raw frame-angle slope factor
on the same mixed parameter set, with a center residual certificate indexed by its quotient. -/
structure PhysicalDriftCertificate (β B : ℝ) where
  amplitude : PhysicalAmplitudeFramePathCertificate (parameterSet β B)
  angle : RawFrameAngleSlopeFactorCertificate (parameterSet β B)
  quotient : (ℝ × ℝ × ℝ) → ℝ → ℝ
  center : CenterResidualSourceCertificate β B quotient

/-- Combine the given amplitude path and raw angle slope factor with the center quotient
obtained from a denominator-cleared kernel. At zero weight the quotient takes the kernel value. -/
@[expose]
noncomputable def PhysicalDriftCertificate.ofAmplitudeAngleKernel
    {β B : ℝ}
    (amplitude : PhysicalAmplitudeFramePathCertificate (parameterSet β B))
    (angle : RawFrameAngleSlopeFactorCertificate (parameterSet β B))
    (kernel : CenterResidualKernelCertificate β B) :
    PhysicalDriftCertificate β B :=
  { amplitude := amplitude
    angle := angle
    quotient := kernelFilledCubicQuotient kernel
    center := kernel.toSourceCertificate }

/-- An amplitude path certificate and a joint raw-frame domain cover with signed slope data
give the physical amplitude-ratio and frame-angle germs on the same parameter set. -/
theorem physicalObservableGerms_of_rawFrameCover
    {β B : ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (amplitude : PhysicalAmplitudeFramePathCertificate (parameterSet β B))
    (data : RawFrameSlopeDataOn D)
    (hcover : ∀ θ, θ ∈ parameterSet β B →
      ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
        z.2 = 0 ∨ D z.1 z.2) :
    IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio)
        (parameterSet β B) 3
        (fun n θ ↦
          (![1, 0,
            (θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18] : Fin 3 → ℝ) n) ∧
      IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).frameAngleIncrement)
        (parameterSet β B) 2
        (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) := by
  have hamp :=
    _root_.DFP.TwoLeg.Mixed.PhysicalAmplitudeFramePathCertificate.truncatedGerm amplitude
  have hangle := physicalFrameAngleGerm_of_rawFrameDomainCover
    (β := β) (B := B) data hcover
  exact ⟨hamp, hangle⟩

/-- An amplitude path, a joint raw-frame domain cover with signed slope data, and a center
residual certificate give both physical observable germs and a uniform cubic center bound. -/
theorem physicalDriftOutputs_of_rawFrameCover
    {β B : ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    {Q : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (amplitude : PhysicalAmplitudeFramePathCertificate (parameterSet β B))
    (data : RawFrameSlopeDataOn D)
    (hcover : ∀ θ, θ ∈ parameterSet β B →
      ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
        z.2 = 0 ∨ D z.1 z.2)
    (center : CenterResidualSourceCertificate β B Q) :
    (IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio)
        (parameterSet β B) 3
        (fun n θ ↦
          (![1, 0,
            (θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18] : Fin 3 → ℝ) n) ∧
      IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).frameAngleIncrement)
        (parameterSet β B) 2
        (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n)) ∧
      (∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
        ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ (2 : ℕ)‖ ≤
        C * |θ.1| * |r| ^ (3 : ℝ)) := by
  have hgerms := physicalObservableGerms_of_rawFrameCover
    (β := β) (B := B) amplitude data hcover
  have hcenter := center.uniformBound
  exact ⟨hgerms, hcenter⟩

/-- A domain covered jointly near radius zero yields the two physical observable germs and
the uniform cubic center bound when it lies in the raw projection domain with positive low
second gradient and the amplitude path and center residual certificates are supplied. -/
theorem physicalDriftOutputs_of_positiveProjectionCover
    {β B : ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    {Q : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (amplitude : PhysicalAmplitudeFramePathCertificate (parameterSet β B))
    (hD : ∀ θ r, D θ r → mixedRawProjectionDomain θ r)
    (hGlo : ∀ θ r, D θ r →
      0 < (independentRadiusSecondGradient (θ, r)).1)
    (hcover : ∀ θ, θ ∈ parameterSet β B →
      ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
        z.2 = 0 ∨ D z.1 z.2)
    (center : CenterResidualSourceCertificate β B Q) :
    (IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio)
        (parameterSet β B) 3
        (fun n θ ↦
          (![1, 0,
            (θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18] : Fin 3 → ℝ) n) ∧
      IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).frameAngleIncrement)
        (parameterSet β B) 2
        (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n)) ∧
      (∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
        ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ (2 : ℕ)‖ ≤
        C * |θ.1| * |r| ^ (3 : ℝ)) := by
  have data : RawFrameSlopeDataOn D :=
    rawFrameSlopeDataOn_of_projectionDomain hD hGlo
  exact physicalDriftOutputs_of_rawFrameCover
    (β := β) (B := B) (Q := Q) amplitude data hcover center

/-- An amplitude path and center residual certificate give the two physical observable germs
and the uniform cubic center bound from a joint raw projection-domain cover. The low
second gradient is automatically positive near radius zero by continuity and its unit value. -/
theorem physicalDriftOutputs_of_projectionCover
    {β B : ℝ}
    {Q : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (amplitude : PhysicalAmplitudeFramePathCertificate (parameterSet β B))
    (hcoverDomain : ∀ θ, θ ∈ parameterSet β B →
      ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
        z.2 = 0 ∨ mixedRawProjectionDomain z.1 z.2)
    (center : CenterResidualSourceCertificate β B Q) :
    (IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio)
        (parameterSet β B) 3
        (fun n θ ↦
          (![1, 0,
            (θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18] : Fin 3 → ℝ) n) ∧
      IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).frameAngleIncrement)
        (parameterSet β B) 2
        (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n)) ∧
      (∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
        ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ (2 : ℕ)‖ ≤
        C * |θ.1| * |r| ^ (3 : ℝ)) := by
  let D : (ℝ × ℝ × ℝ) → ℝ → Prop := fun θ r ↦
    mixedRawProjectionDomain θ r ∧
      0 < (independentRadiusSecondGradient (θ, r)).1
  have hD : ∀ θ r, D θ r → mixedRawProjectionDomain θ r := by
    intro θ r h
    exact h.1
  have hGlo : ∀ θ r, D θ r →
      0 < (independentRadiusSecondGradient (θ, r)).1 := by
    intro θ r h
    exact h.2
  have hcover : ∀ θ, θ ∈ parameterSet β B →
      ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
        z.2 = 0 ∨ D z.1 z.2 := by
    intro θ hθ
    have hdomain := hcoverDomain θ hθ
    have hgradient := secondGradientLow_eventually_pos θ
    filter_upwards [hdomain, hgradient] with z hz hpositive
    by_cases hz0 : z.2 = 0
    · exact Or.inl hz0
    · rcases hz with hz | hz
      · exact False.elim (hz0 hz)
      · exact Or.inr ⟨hz, hpositive⟩
  exact physicalDriftOutputs_of_positiveProjectionCover
    (β := β) (B := B) (Q := Q) (D := D) amplitude hD hGlo hcover center

/-- For β < 1 / 4 and 0 ≤ B, an amplitude path certificate and the automatic projection tube
give both physical observable germs and the uniform cubic center residual bound. -/
theorem physicalDriftOutputs_of_uniformProjectionTube
    {β B : ℝ}
    (amplitude : PhysicalAmplitudeFramePathCertificate (parameterSet β B))
    (hβ_small : β < 1 / 4) (hB : 0 ≤ B) :
    (IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio)
        (parameterSet β B) 3
        (fun n θ ↦
          (![1, 0,
            (θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18] : Fin 3 → ℝ) n) ∧
      IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).frameAngleIncrement)
        (parameterSet β B) 2
        (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n)) ∧
      (∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
        ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ (2 : ℕ)‖ ≤
        C * |θ.1| * |r| ^ (3 : ℝ)) := by
  have hamp :=
    _root_.DFP.TwoLeg.Mixed.PhysicalAmplitudeFramePathCertificate.truncatedGerm amplitude
  have hraw := rawFrameAngle_truncatedGerm_of_parameterSet β B hβ_small
  have hmap := physicalFrameAngle_uncurry_eventuallyEq_raw
    (β := β) (B := B)
  have hangle := frameAngleGerm_of_uncurry_eventuallyEq hmap hraw
  have hcenter := mixedCenterResidual_uniformBound_of_uniformProjectionTube_zeroScale
    β B hβ_small hB
  exact ⟨⟨hamp, hangle⟩, hcenter⟩

/-- The amplitude and angle factors of a physical drift certificate give both physical
observable germs on the same parameter set. -/
theorem PhysicalDriftCertificate.observableGerms
    {β B : ℝ}
    (certificate : PhysicalDriftCertificate β B) :
    IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio)
        (parameterSet β B) 3
        (fun n θ ↦
          (![1, 0,
            (θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18] : Fin 3 → ℝ) n) ∧
      IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).frameAngleIncrement)
        (parameterSet β B) 2
        (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) := by
  have hamp :=
    _root_.DFP.TwoLeg.Mixed.PhysicalAmplitudeFramePathCertificate.truncatedGerm certificate.amplitude
  have hangleRaw := certificate.angle.truncatedGerm
  have hangleMap :=
    physicalFrameAngle_uncurry_eventuallyEq_raw (β := β) (B := B)
  have hangle := frameAngleGerm_of_uncurry_eventuallyEq hangleMap hangleRaw
  exact ⟨hamp, hangle⟩

/-- The center component of a physical drift certificate bounds the full-center residual
uniformly by a constant times the absolute control scale and the cube of the absolute radius. -/
theorem PhysicalDriftCertificate.centerResidualUniformBound
    {β B : ℝ}
    (certificate : PhysicalDriftCertificate β B) :
    ∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
      ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
        centerDriftCoefficient θ * r ^ (2 : ℕ)‖ ≤
      C * |θ.1| * |r| ^ (3 : ℝ) := by
  exact certificate.center.uniformBound

/-- A physical drift certificate gives the amplitude-ratio and frame-angle germs together
with a uniform cubic bound for the full-center residual. -/
theorem PhysicalDriftCertificate.assembledOutputs
    {β B : ℝ}
    (certificate : PhysicalDriftCertificate β B) :
    (IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio)
        (parameterSet β B) 3
        (fun n θ ↦
          (![1, 0,
            (θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18] : Fin 3 → ℝ) n) ∧
      IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).frameAngleIncrement)
        (parameterSet β B) 2
        (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n)) ∧
      (∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
        ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ (2 : ℕ)‖ ≤
        C * |θ.1| * |r| ^ (3 : ℝ)) := by
  have hgerms := certificate.observableGerms
  have hcenter := certificate.centerResidualUniformBound
  exact ⟨hgerms, hcenter⟩

/-- An amplitude path, a raw angle slope factor, and a denominator-cleared center kernel
give the two physical observable germs and the uniform cubic center residual bound. -/
theorem physicalDriftOutputs_of_amplitudeAngleKernel
    {β B : ℝ}
    (amplitude : PhysicalAmplitudeFramePathCertificate (parameterSet β B))
    (angle : RawFrameAngleSlopeFactorCertificate (parameterSet β B))
    (kernel : CenterResidualKernelCertificate β B) :
    (IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio)
        (parameterSet β B) 3
        (fun n θ ↦
          (![1, 0,
            (θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18] : Fin 3 → ℝ) n) ∧
      IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).frameAngleIncrement)
        (parameterSet β B) 2
        (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n)) ∧
      (∃ C > 0, ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
        ‖(observableMap θ.1 (input θ r)).fullCenterDisplacement 0 -
          centerDriftCoefficient θ * r ^ (2 : ℕ)‖ ≤
        C * |θ.1| * |r| ^ (3 : ℝ)) := by
  exact (PhysicalDriftCertificate.ofAmplitudeAngleKernel
    amplitude angle kernel).assembledOutputs

end DFP.TwoLeg.Mixed
