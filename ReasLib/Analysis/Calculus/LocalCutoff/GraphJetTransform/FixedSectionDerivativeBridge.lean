/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import ReasLib.Analysis.Asymptotics.NormRecurrence

/-!
# Derivatives from fixed-section secant limits

A fixed-section secant certificate represents the translated difference quotients
of a function from the real line by evaluations of bounded continuous sections
with a common scalar factor. When the sections converge uniformly, the scaled
limit gives a bounded continuous derivative and hence continuous differentiability.

The module also relates translated little-o estimates to Fréchet derivatives
and derives such estimates from a remainder bound uniform in the base point.
-/

public section

open Filter
open scoped Topology

universe u

namespace LocalCutoff.GraphTransform

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If the translated nonzero secants of `f` agree eventually with `c • s t`
and `s t` tends to `v` at zero, then `f` has derivative `c • v` at `x`. -/
theorem hasDerivAt_of_tendsto_slope_smul
    (f : ℝ → Y) (x c : ℝ) (s : ℝ → Y) (v : Y)
    (hs : Tendsto s (𝓝 0) (𝓝 v))
    (hsecant :
      (fun t : ℝ => t⁻¹ • (f (x + t) - f x)) =ᶠ[nhdsWithin 0 ({0}ᶜ : Set ℝ)]
        (fun t => c • s t)) :
    HasDerivAt f (c • v) x := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have hscaled : Tendsto (fun t : ℝ => c • s t)
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (𝓝 (c • v)) := by
    exact (hs.const_smul c).mono_left nhdsWithin_le_nhds
  exact hscaled.congr' hsecant.symm

/-- Convergence of bounded continuous sections and an eventual scaled-secant
formula at an evaluation point `w` give the derivative `c • v w` at `x`. -/
theorem hasDerivAt_of_tendsto_boundedSection_eval_smul
    {α : Type*} [TopologicalSpace α]
    (f : ℝ → Y) (x c : ℝ)
    (sections : ℝ → BoundedContinuousFunction α Y)
    (w : α) (v : BoundedContinuousFunction α Y)
    (hsections : Tendsto sections (𝓝 0) (𝓝 v))
    (hsecant :
      (fun t : ℝ => t⁻¹ • (f (x + t) - f x)) =ᶠ[nhdsWithin 0 ({0}ᶜ : Set ℝ)]
        (fun t => c • sections t w)) :
    HasDerivAt f (c • v w) x := by
  have heval : Tendsto (fun t : ℝ => sections t w) (𝓝 0) (𝓝 (v w)) := by
    exact ((BoundedContinuousFunction.lipschitz_eval_const w).continuous.continuousAt.tendsto).comp
      hsections
  exact hasDerivAt_of_tendsto_slope_smul f x c (fun t => sections t w) (v w) heval hsecant

/-- Uniform convergence of bounded continuous sections, together with a scaled
nonzero-secant formula at every base point, gives the derivative `c • v x` at every `x`. -/
theorem hasDerivAt_of_tendsto_boundedSection_slope_smul
    (f : ℝ → Y) (c : ℝ)
    (sections : ℝ → BoundedContinuousFunction ℝ Y)
    (v : BoundedContinuousFunction ℝ Y)
    (hsections : Tendsto sections (𝓝 0) (𝓝 v))
    (hsecant : ∀ x : ℝ,
      (fun t : ℝ => t⁻¹ • (f (x + t) - f x)) =ᶠ[nhdsWithin 0 ({0}ᶜ : Set ℝ)]
        (fun t => c • sections t x)) :
    ∀ x, HasDerivAt f (c • v x) x := by
  intro x
  exact hasDerivAt_of_tendsto_boundedSection_eval_smul f x c sections x v
    hsections (hsecant x)

/- ReasLib/Analysis/Calculus/LocalCutoff/GraphJetTransform/FixedSectionDerivativeBridge.lean:
Fixed-section secant certificates and their derivative consequences. -/
/-- A fixed-section secant certificate records bounded continuous sections converging
uniformly to a limit section and, at every base point, a translated nonzero-secant
formula with a common real scale. These data determine the derivatives of `f` and
certify holonomicity through the scaled limit section. -/
structure FixedSectionSecantCertificate (f : ℝ → Y) where
  scale : ℝ
  sections : ℝ → BoundedContinuousFunction ℝ Y
  limitSection : BoundedContinuousFunction ℝ Y
  sections_tendsto : Tendsto sections (𝓝 0) (𝓝 limitSection)
  secant_formula : ∀ x : ℝ,
    (fun t : ℝ => t⁻¹ • (f (x + t) - f x)) =ᶠ[nhdsWithin 0 ({0}ᶜ : Set ℝ)]
      (fun t => scale • sections t x)

/-- The bounded continuous derivative section represented by a fixed-section
secant certificate is its scale times its limiting section. -/
def FixedSectionSecantCertificate.derivativeSection
    {f : ℝ → Y} (certificate : FixedSectionSecantCertificate f) :
    BoundedContinuousFunction ℝ Y :=
  certificate.scale • certificate.limitSection

/-- Evaluation of the derivative section is the scaled value of the limiting section. -/
theorem FixedSectionSecantCertificate.derivativeSection_apply
    {f : ℝ → Y} (certificate : FixedSectionSecantCertificate f) (x : ℝ) :
    certificate.derivativeSection x = certificate.scale • certificate.limitSection x := by
  rfl

/-- A fixed-section secant certificate gives the derivative of `f` at every base
point as its scale times the value of its limiting section. -/
theorem FixedSectionSecantCertificate.hasDerivAt
    {f : ℝ → Y} (certificate : FixedSectionSecantCertificate f) :
    ∀ x, HasDerivAt f (certificate.scale • certificate.limitSection x) x := by
  exact hasDerivAt_of_tendsto_boundedSection_slope_smul f certificate.scale
    certificate.sections certificate.limitSection certificate.sections_tendsto
    certificate.secant_formula

/-- A fixed-section secant certificate gives a translated first-order little-o
remainder at every base point for the linear map determined by its scaled limit section. -/
theorem FixedSectionSecantCertificate.isLittleO_shift
    {f : ℝ → Y} (certificate : FixedSectionSecantCertificate f) :
    ∀ x, (fun h : ℝ => f (x + h) - f x -
      (ContinuousLinearMap.toSpanSingleton ℝ
        (certificate.scale • certificate.limitSection x)) h) =o[𝓝 0]
      (fun h : ℝ => h) := by
  intro x
  have hderiv := (certificate.hasDerivAt x).hasFDerivAt
  exact (hasFDerivAt_iff_isLittleO_nhds_zero.mp hderiv)

/-- For a fixed continuous linear map `A`, a translated-remainder estimate with
a positive radius uniform over every base point gives the corresponding little-o
statement at each base point. -/
theorem isLittleO_shift_of_uniform_remainder
    {f : ℝ → Y} (A : ℝ →L[ℝ] Y)
    (hbound : ∀ ε > 0, ∃ δ > 0, ∀ x h : ℝ, ‖h‖ < δ →
      ‖f (x + h) - f x - A h‖ ≤ ε * ‖h‖) :
    ∀ x, (fun h : ℝ => f (x + h) - f x - A h) =o[𝓝 0]
      (fun h : ℝ => h) := by
  intro x
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hεbound⟩ := hbound ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  have hh' : ‖h‖ < δ := by
    simpa only [Metric.mem_ball, dist_zero_right] using hh
  exact hεbound x h hh'

/-- A translated first-order little-o remainder determines the Fréchet derivative
`A` of `p` at the base point `u`. -/
theorem hasFDerivAt_of_isLittleO_shift_bridge
    (p : ℝ → Y) (u : ℝ) (A : ℝ →L[ℝ] Y)
    (h : (fun h : ℝ => p (u + h) - p u - A h) =o[𝓝 0] (fun h : ℝ => h)) :
    HasFDerivAt p A u := by
  exact hasFDerivAt_iff_isLittleO_nhds_zero.mpr h

/-- A fixed-section secant certificate with a bounded continuous limit section
makes its map globally first-order continuously differentiable. -/
theorem FixedSectionSecantCertificate.contDiff_one
    {f : ℝ → Y} (certificate : FixedSectionSecantCertificate f) :
    ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_deriv]
  constructor
  · intro x
    exact (certificate.hasDerivAt x).differentiableAt
  · have hderiv : deriv f =
        fun x ↦ certificate.scale • certificate.limitSection x := by
      funext x
      exact (certificate.hasDerivAt x).deriv
    rw [hderiv]
    exact continuous_const.smul certificate.limitSection.continuous

end LocalCutoff.GraphTransform
