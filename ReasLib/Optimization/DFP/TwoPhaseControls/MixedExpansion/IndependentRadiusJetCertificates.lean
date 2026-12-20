/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

public section

noncomputable section

open scoped BigOperators

namespace DFP.TwoLeg.Mixed

/-!
This file contains coefficient-extraction adapters for the independent-radius mixed
expansion.  They keep the analytic and algebraic parts of a proof separate: a caller only
has to provide the regularity and the first few iterated derivatives of a scalar path.
-/

/-- Joint `C³` regularity at radius zero on `K` and value, first derivative, and second
derivative equal to `0`, `1`, and `2 * c θ` give the factorial-normalized truncated
radius germ with coefficients `[0, 1, c θ]`. -/
theorem independentRadiusTruncatedGerm_of_threeDerivativeData
    {f : (ℝ × ℝ × ℝ) → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)}
    {c : (ℝ × ℝ × ℝ) → ℝ}
    (hregular : ∀ θ, θ ∈ K →
      ContDiffAt ℝ 3 (Function.uncurry f) (θ, 0))
    (hzero : ∀ θ, θ ∈ K → f θ 0 = 0)
    (hlinear : ∀ θ, θ ∈ K → iteratedDeriv 1 (f θ) 0 = 1)
    (hquadratic : ∀ θ, θ ∈ K → iteratedDeriv 2 (f θ) 0 = 2 * c θ) :
    IndependentRadiusTruncatedGerm f K 3
      (fun n θ ↦ (![0, 1, c θ] : Fin 3 → ℝ) n) := by
  refine ⟨hregular, ?_⟩
  intro n θ hθ
  rw [FiniteTaylorJet.scalarCoeff_ofFunction]
  fin_cases n
  · simp [hzero θ hθ]
  · simp [hlinear θ hθ]
  · norm_num [hquadratic θ hθ]
    ring

/-- Joint `C²` regularity at radius zero on `K`, with value `c₀ θ` and first derivative
`c₁ θ`, gives the factorial-normalized truncated radius germ with coefficients
`[c₀ θ, c₁ θ]`. -/
theorem independentRadiusTruncatedGerm_of_twoDerivativeData
    {f : (ℝ × ℝ × ℝ) → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)}
    {c₀ c₁ : (ℝ × ℝ × ℝ) → ℝ}
    (hregular : ∀ θ, θ ∈ K →
      ContDiffAt ℝ 2 (Function.uncurry f) (θ, 0))
    (hzero : ∀ θ, θ ∈ K → f θ 0 = c₀ θ)
    (hlinear : ∀ θ, θ ∈ K → iteratedDeriv 1 (f θ) 0 = c₁ θ) :
    IndependentRadiusTruncatedGerm f K 2
      (fun n θ ↦ (![c₀ θ, c₁ θ] : Fin 2 → ℝ) n) := by
  refine ⟨hregular, ?_⟩
  intro n θ hθ
  rw [FiniteTaylorJet.scalarCoeff_ofFunction]
  fin_cases n
  · simp [hzero θ hθ]
  · simp [hlinear θ hθ]

/-- For a scalar slope family jointly `C²` at radius zero on `K`, with
zero value and radius derivative `a θ` there, arctangent gives the
factorial-normalized independent-radius germ with coefficients `[0, a θ]`.
The hypotheses are on the scalar slopes, so the transport applies independently
of how the slopes are obtained. -/
theorem independentRadiusTruncatedGerm_of_arctan_zero_slope
    {f : (ℝ × ℝ × ℝ) → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)}
    {a : (ℝ × ℝ × ℝ) → ℝ}
    (hregular : ∀ θ, θ ∈ K →
      ContDiffAt ℝ 2 (Function.uncurry f) (θ, 0))
    (hzero : ∀ θ, θ ∈ K → f θ 0 = 0)
    (hlinear : ∀ θ, θ ∈ K → deriv (f θ) 0 = a θ) :
    IndependentRadiusTruncatedGerm
      (fun θ r ↦ Real.arctan (f θ r)) K 2
      (fun n θ ↦ (![0, a θ] : Fin 2 → ℝ) n) := by
  have houtputRegular : ∀ θ, θ ∈ K →
      ContDiffAt ℝ 2
        (Function.uncurry (fun η r ↦ Real.arctan (f η r))) (θ, 0) := by
    intro θ hθ
    exact (hregular θ hθ).arctan
  have houtputZero : ∀ θ, θ ∈ K →
      (fun r ↦ Real.arctan (f θ r)) 0 = 0 := by
    intro θ hθ
    simp only [hzero θ hθ, Real.arctan_zero]
  have houtputLinear : ∀ θ, θ ∈ K →
      iteratedDeriv 1 (fun r ↦ Real.arctan (f θ r)) 0 = a θ := by
    intro θ hθ
    have htwo_ne_zero : (2 : WithTop ENat) ≠ 0 := by
      norm_num
    have hsliceMap : ContDiffAt ℝ 2 (fun r : ℝ ↦ (θ, r)) 0 := by
      fun_prop
    have hslice : ContDiffAt ℝ 2 (f θ) 0 := by
      exact (hregular θ hθ).comp 0 hsliceMap
    have hfd : HasDerivAt (f θ) (deriv (f θ) 0) 0 :=
      (hslice.differentiableAt htwo_ne_zero).hasDerivAt
    have hderiv : deriv (fun r ↦ Real.arctan (f θ r)) 0 = a θ := by
      rw [hfd.arctan.deriv, hzero θ hθ, hlinear θ hθ]
      norm_num
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hderiv
  exact independentRadiusTruncatedGerm_of_twoDerivativeData
    houtputRegular houtputZero houtputLinear

/-- A raw slope and a frame angle related globally by arctangent, with a coefficient
family giving the radius derivative at zero. On `K`, the raw slope is jointly `C²`
at radius zero and vanishes there. -/
structure FrameAngleArctanGermCertificate
    (rawSlope frameAngle : (ℝ × ℝ × ℝ) → ℝ → ℝ)
    (K : Set (ℝ × ℝ × ℝ)) where
  coefficient : (ℝ × ℝ × ℝ) → ℝ
  regularity : ∀ θ, θ ∈ K →
    ContDiffAt ℝ 2 (Function.uncurry rawSlope) (θ, 0)
  zero : ∀ θ, θ ∈ K → rawSlope θ 0 = 0
  derivative : ∀ θ, θ ∈ K → deriv (rawSlope θ) 0 = coefficient θ
  frameAngle_eq_arctan : ∀ θ r, frameAngle θ r = Real.arctan (rawSlope θ r)

/-- Build a certificate for the literal arctangent of a raw slope family that is
jointly `C²` at radius zero on `K`, vanishes there, and has the prescribed
radius derivative. -/
def FrameAngleArctanGermCertificate.ofSlope
    {rawSlope : (ℝ × ℝ × ℝ) → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (coefficient : (ℝ × ℝ × ℝ) → ℝ)
    (regularity : ∀ θ, θ ∈ K → ContDiffAt ℝ 2 (Function.uncurry rawSlope) (θ, 0))
    (zero : ∀ θ, θ ∈ K → rawSlope θ 0 = 0)
    (derivative : ∀ θ, θ ∈ K → deriv (rawSlope θ) 0 = coefficient θ) :
    FrameAngleArctanGermCertificate rawSlope
      (fun θ r ↦ Real.arctan (rawSlope θ r)) K where
  coefficient := coefficient
  regularity := regularity
  zero := zero
  derivative := derivative
  frameAngle_eq_arctan := fun _ _ ↦ rfl

/-- A certified arctangent frame angle has an order-two independent-radius
truncated germ on `K`, retaining the constant coefficient zero and the linear
coefficient given by the raw slope's radius derivative. -/
theorem FrameAngleArctanGermCertificate.toIndependentRadiusTruncatedGerm
    {rawSlope frameAngle : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {K : Set (ℝ × ℝ × ℝ)}
    (certificate : FrameAngleArctanGermCertificate rawSlope frameAngle K) :
    IndependentRadiusTruncatedGerm frameAngle K 2
      (fun n θ ↦ (![0, certificate.coefficient θ] : Fin 2 → ℝ) n) := by
  have hframe : frameAngle = (fun θ r ↦ Real.arctan (rawSlope θ r)) := by
    funext θ r
    exact certificate.frameAngle_eq_arctan θ r
  have hgerm := congrArg
    (fun angle ↦ IndependentRadiusTruncatedGerm angle K 2
      (fun n θ ↦ (![0, certificate.coefficient θ] : Fin 2 → ℝ) n)) hframe
  rw [hgerm]
  exact independentRadiusTruncatedGerm_of_arctan_zero_slope
    certificate.regularity certificate.zero certificate.derivative

/-- At radius zero for every parameter in `K`, the certified raw slope
vanishes and its radius derivative equals the stored coefficient. -/
theorem FrameAngleArctanGermCertificate.rawSlope_germ
    {rawSlope frameAngle : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {K : Set (ℝ × ℝ × ℝ)}
    (certificate : FrameAngleArctanGermCertificate rawSlope frameAngle K) :
    ∀ θ ∈ K, rawSlope θ 0 = 0 ∧ deriv (rawSlope θ) 0 = certificate.coefficient θ := by
  intro θ hθ
  exact ⟨certificate.zero θ hθ, certificate.derivative θ hθ⟩

/- The following adapters align the full coefficient indexing with the
   truncated interface used by the compact remainder estimates. -/

/-- An order-`m` independent-radius coefficient germ restricts to the coefficients
below degree `m` by indexing the same jet with `Fin.castSucc`. -/
theorem independentRadiusTruncatedGerm_of_coefficientGerm
    {f : (ℝ × ℝ × ℝ) → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
    {coeff : Fin (m + 1) → (ℝ × ℝ × ℝ) → ℝ}
    (hGerm : IndependentRadiusCoefficientGerm f K m coeff) :
    IndependentRadiusTruncatedGerm f K m
      (fun n θ ↦ coeff n.castSucc θ) := by
  refine ⟨hGerm.regularity, ?_⟩
  intro n θ hθ
  exact hGerm.coefficient_eq n.castSucc θ hθ

/-- A truncated order-`m` independent-radius germ and the coefficient identity at
`Fin.last m` reconstruct the full order-`m` coefficient germ. -/
theorem independentRadiusCoefficientGerm_of_truncatedGerm
    {f : (ℝ × ℝ × ℝ) → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
    {coeff : Fin (m + 1) → (ℝ × ℝ × ℝ) → ℝ}
    (hGerm : IndependentRadiusTruncatedGerm f K m
      (fun n θ ↦ coeff n.castSucc θ))
    (htop : ∀ θ, θ ∈ K →
      (FiniteTaylorJet.ofFunction ℝ m (f θ) 0).scalarCoeff (Fin.last m) =
        coeff (Fin.last m) θ) :
    IndependentRadiusCoefficientGerm f K m coeff := by
  refine ⟨hGerm.regularity, ?_⟩
  intro n θ hθ
  refine Fin.lastCases ?_ (fun i => ?_) n
  · exact htop θ hθ
  · exact hGerm.coefficient_eq i θ hθ

/-- On compact `K`, a truncated order-`m` radius germ and its top coefficient
identity give a uniform remainder bound after subtracting the Taylor polynomial
through degree `m`, with exponent `m` and any prescribed positive constant `C`. -/
theorem uniformRemainderOn_of_truncatedGerm_and_topCoefficient
    {f : (ℝ × ℝ × ℝ) → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)} {m : ℕ}
    {coeff : Fin (m + 1) → (ℝ × ℝ × ℝ) → ℝ}
    (hK : IsCompact K)
    (hGerm : IndependentRadiusTruncatedGerm f K m
      (fun n θ ↦ coeff n.castSucc θ))
    (htop : ∀ θ, θ ∈ K →
      (FiniteTaylorJet.ofFunction ℝ m (f θ) 0).scalarCoeff (Fin.last m) =
        coeff (Fin.last m) θ)
    (C : ℝ) (hC : 0 < C) :
    Asymptotics.IsUniformRemainderOn
      (fun θ r ↦ f θ r - ∑ n : Fin (m + 1), coeff n θ * r ^ (n : ℕ))
      K C (m : ℝ) := by
  exact uniformRemainderOn_of_independentRadiusGerm hK
    (independentRadiusCoefficientGerm_of_truncatedGerm hGerm htop) C hC

end DFP.TwoLeg.Mixed
