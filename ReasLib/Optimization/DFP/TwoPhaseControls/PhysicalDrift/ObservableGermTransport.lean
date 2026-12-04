/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseControls/PhysicalDrift/ObservableGermTransport.lean
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedMap
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusSecondGradientGermTransport
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawObservable

/-!
# Transport of the amplitude and frame-angle germs

Joint eventual equality near each parameter triple at radius zero transports
truncated independent-radius germs from normal forms to the mixed observables.
The amplitude is transported through quadratic order and the frame-angle
increment through linear order.

When the raw amplitude agrees locally with the normalized low coordinate of
the second gradient, the amplitude has constant term one, zero linear term,
and the explicit quadratic coefficient of that coordinate.
-/

public section

open Filter
open scoped Topology

namespace DFP.TwoLeg.Mixed

/-- The mixed observable's amplitude ratio inherits the order-three truncated radius germ
of a normal form that agrees with it jointly near `(θ, 0)` for every `θ ∈ K`. -/
theorem amplitudeGerm_of_uncurry_eventuallyEq
    {K : Set (ℝ × ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {coeff : Fin 3 → (ℝ × ℝ × ℝ) → ℝ}
    (hmap : ∀ θ, θ ∈ K →
      Function.uncurry
          (fun η r ↦ (observableMap η.1 (input η r)).amplitudeRatio) =ᶠ[𝓝 (θ, 0)]
        (Function.uncurry g))
    (hGerm : IndependentRadiusTruncatedGerm g K 3 coeff) :
    IndependentRadiusTruncatedGerm
      (fun θ r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio) K 3 coeff := by
  exact observableScalarGerm_of_uncurry_eventuallyEq hmap hGerm

/-- The mixed observable's frame-angle increment inherits the order-two truncated radius germ
of a normal form that agrees with it jointly near `(θ, 0)` for every `θ ∈ K`. -/
theorem frameAngleGerm_of_uncurry_eventuallyEq
    {K : Set (ℝ × ℝ × ℝ)}
    {g : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {coeff : Fin 2 → (ℝ × ℝ × ℝ) → ℝ}
    (hmap : ∀ θ, θ ∈ K →
      Function.uncurry
          (fun η r ↦ (observableMap η.1 (input η r)).frameAngleIncrement) =ᶠ[𝓝 (θ, 0)]
        (Function.uncurry g))
    (hGerm : IndependentRadiusTruncatedGerm g K 2 coeff) :
    IndependentRadiusTruncatedGerm
      (fun θ r ↦ (observableMap θ.1 (input θ r)).frameAngleIncrement) K 2 coeff := by
  exact observableScalarGerm_of_uncurry_eventuallyEq hmap hGerm

/-- The mixed observable inherits the order-three amplitude-ratio germ and the order-two
frame-angle germ from their respective normal forms when each agrees with its projection
jointly near `(θ, 0)` for every `θ ∈ K`. -/
theorem pairedObservableGerms_of_uncurry_eventuallyEq
    {K : Set (ℝ × ℝ × ℝ)}
    {amplitudeNormalForm angleNormalForm : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    {amplitudeCoeff : Fin 3 → (ℝ × ℝ × ℝ) → ℝ}
    {angleCoeff : Fin 2 → (ℝ × ℝ × ℝ) → ℝ}
    (hamplitude : ∀ θ, θ ∈ K →
      Function.uncurry
          (fun η r ↦ (observableMap η.1 (input η r)).amplitudeRatio) =ᶠ[𝓝 (θ, 0)]
        (Function.uncurry amplitudeNormalForm))
    (hangle : ∀ θ, θ ∈ K →
      Function.uncurry
          (fun η r ↦ (observableMap η.1 (input η r)).frameAngleIncrement) =ᶠ[𝓝 (θ, 0)]
        (Function.uncurry angleNormalForm))
    (hamplitudeGerm : IndependentRadiusTruncatedGerm amplitudeNormalForm K 3 amplitudeCoeff)
    (hangleGerm : IndependentRadiusTruncatedGerm angleNormalForm K 2 angleCoeff) :
    IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio) K 3 amplitudeCoeff ∧
      IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).frameAngleIncrement) K 2 angleCoeff := by
  constructor
  · exact amplitudeGerm_of_uncurry_eventuallyEq hamplitude hamplitudeGerm
  · exact frameAngleGerm_of_uncurry_eventuallyEq hangle hangleGerm

/-- If the raw amplitude agrees jointly with the normalized second-gradient low
coordinate near `(θ, 0)` for each `θ ∈ K`, the physical amplitude ratio at the mixed
input has an order-three truncated radius germ with coefficients `1`, `0`, and
`(θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18`. -/
theorem amplitudeRatio_truncatedGerm_of_raw_secondGradientLow
    {K : Set (ℝ × ℝ × ℝ)}
    (hraw : ∀ θ, θ ∈ K →
      Function.uncurry
          (fun η r ↦ mixedIndependentRawAmplitude η.1 r
            (2 + η.2.1 * η.1 * r) (1 + η.2.2 * η.1 * r)) =ᶠ[𝓝 (θ, 0)]
        Function.uncurry
          (fun η r ↦ (independentRadiusSecondGradient (η, r)).1)) :
    IndependentRadiusTruncatedGerm
        (fun θ r ↦ (observableMap θ.1 (input θ r)).amplitudeRatio) K 3
        (fun n θ ↦
          (![1, 0,
            (θ.1 ^ 2 * (24 * θ.2.2 - 4 * θ.2.1 + 384) - 117) / 18] : Fin 3 → ℝ) n) := by
  have hphysical :=
    amplitudeRatio_uncurry_eventuallyEq_secondGradientLow_of_raw hraw
  have hlow := independentRadiusSecondGradientLow_truncatedGerm_generic (K := K)
  simpa only using
    (amplitudeGerm_of_uncurry_eventuallyEq hphysical hlow)

end DFP.TwoLeg.Mixed
