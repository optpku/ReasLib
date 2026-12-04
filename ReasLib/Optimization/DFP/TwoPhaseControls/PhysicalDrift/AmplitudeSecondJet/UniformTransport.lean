/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseControls/PhysicalDrift/AmplitudeSecondJet/UniformTransport.lean
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.AmplitudeSecondJet.RecoveredRadius
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusQuadraticGermTransport

/-!
# Uniform cubic remainder for the recovered amplitude

The recovered amplitude has constant term one and explicit linear and quadratic
coefficients in the independent radius. Joint `C³` regularity and agreement
with the spectral–gradient quotient near zero on each parameter slice identify
these Taylor coefficients. On compact sets of parameter triples the error after
subtracting the quadratic polynomial is bounded uniformly by a constant times
the cube of the absolute radius.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace DFP.TwoLeg.Mixed

/-- The coefficient of the linear radius term in the recovered physical amplitude germ. -/
@[expose]
def recoveredAmplitudeLinearCoeff (θ : ℝ × ℝ × ℝ) : ℝ :=
  θ.1 * (6 * θ.2.2 + 5 * θ.2.1 - 300) / 18

/-- The coefficient of the quadratic radius term in the recovered physical amplitude germ. -/
@[expose]
def recoveredAmplitudeQuadraticCoeff (θ : ℝ × ℝ × ℝ) : ℝ :=
  -(36 * θ.2.2 ^ 2 * θ.1 ^ 2 - 21 * θ.2.2 * θ.2.1 * θ.1 ^ 2 +
      3636 * θ.2.2 * θ.1 ^ 2 + 4 * θ.2.1 ^ 2 * θ.1 ^ 2 +
      1158 * θ.2.1 * θ.1 ^ 2 - 450 * θ.1 ^ 2 - 486) / 162

/-- Joint `C³` regularity at radius zero and eventual equality on each radius slice
with the recovered spectral–gradient quotient give the three-term amplitude germ
with constant coefficient one. -/
theorem recoveredAmplitudeTruncatedGerm
    {amplitude : (ℝ × ℝ × ℝ) → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hregular : ∀ θ, θ ∈ K →
      ContDiffAt ℝ 3 (Function.uncurry amplitude) (θ, 0))
    (hphysical : ∀ θ, θ ∈ K →
      amplitude θ =ᶠ[𝓝 0]
        (fun r ↦
          (independentRadiusSecondSpectral (θ, r)).1 *
              (independentRadiusSecondGradient (θ, r)).1 /
            ((independentRadiusSecondSpectral (θ, r)).2 *
              (independentRadiusSecondGradient (θ, r)).2))) :
    IndependentRadiusTruncatedGerm amplitude K 3
      (fun n θ ↦
        (![1, recoveredAmplitudeLinearCoeff θ,
          recoveredAmplitudeQuadraticCoeff θ] : Fin 3 → ℝ) n) := by
  have hgerm : ∀ θ, θ ∈ K →
      HasQuadraticGerm (amplitude θ) 1
        (recoveredAmplitudeLinearCoeff θ)
        (recoveredAmplitudeQuadraticCoeff θ) := by
    intro θ hθ
    have hsliceMap : ContDiffAt ℝ 3 (fun r : ℝ ↦ (θ, r)) 0 := by
      fun_prop
    have hslice : ContDiffAt ℝ 3 (amplitude θ) 0 := by
      have hcomp := (hregular θ hθ).comp 0 hsliceMap
      have hfun : (Function.uncurry amplitude ∘ Prod.mk θ) = amplitude θ := by
        funext r
        rfl
      rw [hfun] at hcomp
      exact hcomp
    have hquadratic := recoveredAmplitudeQuadraticGerm
      θ (hphysical θ hθ) hslice.continuousAt
    simpa only [recoveredAmplitudeLinearCoeff,
      recoveredAmplitudeQuadraticCoeff] using hquadratic
  exact independentRadiusTruncatedGerm_of_quadraticGerms hregular hgerm

/-- On a compact set of parameter triples, joint `C³` regularity at radius zero and
eventual equality on each radius slice with the recovered spectral–gradient quotient
give a uniform cubic bound after subtracting the quadratic amplitude polynomial. -/
theorem recoveredAmplitudeUniformCubicRemainder
    {amplitude : (ℝ × ℝ × ℝ) → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hK : IsCompact K)
    (hregular : ∀ θ, θ ∈ K →
      ContDiffAt ℝ 3 (Function.uncurry amplitude) (θ, 0))
    (hphysical : ∀ θ, θ ∈ K →
      amplitude θ =ᶠ[𝓝 0]
        (fun r ↦
          (independentRadiusSecondSpectral (θ, r)).1 *
              (independentRadiusSecondGradient (θ, r)).1 /
            ((independentRadiusSecondSpectral (θ, r)).2 *
              (independentRadiusSecondGradient (θ, r)).2))) :
    ∃ C > 0, Asymptotics.IsUniformRemainderOn
      (fun θ r ↦ amplitude θ r - 1 -
        recoveredAmplitudeLinearCoeff θ * r -
        recoveredAmplitudeQuadraticCoeff θ * r ^ 2) K C 3 := by
  have hGerm := recoveredAmplitudeTruncatedGerm
    hregular hphysical
  have hthreePos : 0 < (3 : ℕ) := by
    norm_num
  obtain ⟨C, hC, hraw⟩ := uniformRemainderOn_of_independentRadiusTruncatedGerm
    hthreePos hK hGerm
  refine ⟨C, hC, ?_⟩
  have hpolynomial (θ : ℝ × ℝ × ℝ) (r : ℝ) :
      (∑ n : Fin 3,
        (![1, recoveredAmplitudeLinearCoeff θ,
          recoveredAmplitudeQuadraticCoeff θ] : Fin 3 → ℝ) n * r ^ (n : ℕ)) =
        1 + recoveredAmplitudeLinearCoeff θ * r + recoveredAmplitudeQuadraticCoeff θ * r ^ 2 := by
    norm_num [Fin.sum_univ_succ, add_assoc]
  have hremainder :
      (fun θ r ↦ amplitude θ r - ∑ n : Fin 3,
        (![1, recoveredAmplitudeLinearCoeff θ,
          recoveredAmplitudeQuadraticCoeff θ] : Fin 3 → ℝ) n * r ^ (n : ℕ)) =
      (fun θ r ↦ amplitude θ r - 1 -
        recoveredAmplitudeLinearCoeff θ * r - recoveredAmplitudeQuadraticCoeff θ * r ^ 2) := by
    funext θ r
    rw [hpolynomial]
    ring
  rw [hremainder] at hraw
  simpa only [Nat.cast_ofNat] using hraw

end DFP.TwoLeg.Mixed
