/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.RawFrameSlope
import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusJetCertificates
import ReasLib.Analysis.Calculus.FiniteTaylorJet.UniformRemainder
import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.ObservableGermTransport
import ReasLib.Topology.Filter.UncurrySlice
import Mathlib.Tactic.NormNum

/-!
# Raw relative-frame slope and angle near radius zero

A neighborhood covered by the zero-radius branch and a domain with signed-frame
data identifies the raw slope with the canonical slope. The same identification
passes through arctangent to the raw angle, both jointly in parameter and radius
and on each fixed-parameter slice. The slope and angle have constant term zero
and linear term `-3 * r`.

A common projection neighborhood with positive second-leg low gradient supplies
the signed-frame data. The angle germ also transfers to the physical frame-angle
observable.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace DFP.TwoLeg.Mixed

/-- A local zero-radius/punctured cover gives the
uncurried raw slope equality consumed by an independent-radius germ proof. -/
theorem rawFrameSlope_uncurry_eventuallyEq_canonical_of_cover
    {θ : ℝ × ℝ × ℝ}
    (hcover : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      z.2 = 0 ∨ RawFrameSlopeData z.1 z.2) :
    Function.uncurry mixedIndependentRawFrameAngleSlopeAlongInput =ᶠ[𝓝 (θ, 0)]
      Function.uncurry canonicalFrameSlope := by
  filter_upwards [hcover] with z hz
  change mixedIndependentRawFrameAngleSlopeAlongInput z.1 z.2 =
    canonicalFrameSlope z.1 z.2
  exact rawFrameSlope_eq_canonical_of_zero_or hz

/-- A joint raw-to-canonical slope equality
restricts to the radius slice at a fixed parameter. -/
theorem rawFrameSlope_eventuallyEq_canonical_of_cover
    {θ : ℝ × ℝ × ℝ}
    (hcover : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      z.2 = 0 ∨ RawFrameSlopeData z.1 z.2) :
    mixedIndependentRawFrameAngleSlopeAlongInput θ =ᶠ[𝓝 (0 : ℝ)]
      canonicalFrameSlope θ := by
  exact (rawFrameSlope_uncurry_eventuallyEq_canonical_of_cover hcover).uncurry_slice

/-- The same local cover transports the raw
frame-angle evaluator to the canonical arctangent coordinate. -/
theorem rawFrameAngle_uncurry_eventuallyEq_canonical_of_cover
    {θ : ℝ × ℝ × ℝ}
    (hcover : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      z.2 = 0 ∨ RawFrameSlopeData z.1 z.2) :
    Function.uncurry
          (fun η r ↦ mixedIndependentRawFrameAngle η.1 r
            (2 + η.2.1 * η.1 * r) (1 + η.2.2 * η.1 * r)) =ᶠ[𝓝 (θ, 0)]
      Function.uncurry (fun η r ↦ Real.arctan (canonicalFrameSlope η r)) := by
  filter_upwards [hcover] with z hz
  change mixedIndependentRawFrameAngle z.1.1 z.2
      (2 + z.1.2.1 * z.1.1 * z.2)
      (1 + z.1.2.2 * z.1.1 * z.2) =
    Real.arctan (canonicalFrameSlope z.1 z.2)
  exact rawFrameAngle_eq_canonical_of_zero_or hz

/-- A joint raw-to-canonical angle equality
restricts to the radius slice at a fixed parameter. -/
theorem rawFrameAngle_eventuallyEq_canonical_of_cover
    {θ : ℝ × ℝ × ℝ}
    (hcover : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      z.2 = 0 ∨ RawFrameSlopeData z.1 z.2) :
    (fun r ↦ mixedIndependentRawFrameAngle θ.1 r
      (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)) =ᶠ[𝓝 (0 : ℝ)]
      (fun r ↦ Real.arctan (canonicalFrameSlope θ r)) := by
  exact (rawFrameAngle_uncurry_eventuallyEq_canonical_of_cover hcover).uncurry_slice

/-- A zero-radius or domain cover transports a raw slope
family to the canonical frame slope without exposing the certificate fields. -/
theorem rawFrameSlope_uncurry_eventuallyEq_canonical_of_domainCover
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : RawFrameSlopeDataOn D)
    {θ : ℝ × ℝ × ℝ}
    (hcover : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      z.2 = 0 ∨ D z.1 z.2) :
    Function.uncurry mixedIndependentRawFrameAngleSlopeAlongInput =ᶠ[𝓝 (θ, 0)]
      Function.uncurry canonicalFrameSlope := by
  have hcertificate : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      z.2 = 0 ∨ RawFrameSlopeData z.1 z.2 := by
    filter_upwards [hcover] with z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (data z.1 z.2 hz)
  exact rawFrameSlope_uncurry_eventuallyEq_canonical_of_cover hcertificate

/-- A domain-cover slope equality restricts
to the radius slice at a fixed parameter. -/
theorem rawFrameSlope_eventuallyEq_canonical_of_domainCover
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : RawFrameSlopeDataOn D)
    {θ : ℝ × ℝ × ℝ}
    (hcover : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      z.2 = 0 ∨ D z.1 z.2) :
    mixedIndependentRawFrameAngleSlopeAlongInput θ =ᶠ[𝓝 (0 : ℝ)]
      canonicalFrameSlope θ := by
  exact (rawFrameSlope_uncurry_eventuallyEq_canonical_of_domainCover data hcover).uncurry_slice

/-- The low component of the normalized second gradient is positive jointly near
radius zero at each parameter triple. -/
theorem secondGradientLow_eventually_pos (θ : ℝ × ℝ × ℝ) :
    ∀ᶠ z in 𝓝 (θ, 0), 0 < (independentRadiusSecondGradient z).1 := by
  have hGloCont : ContinuousAt
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ (independentRadiusSecondGradient z).1) (θ, 0) :=
    continuousAt_fst.comp (independentRadiusSecondGradient_analyticAt θ).continuousAt
  apply hGloCont.eventually
  have hbase :
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ (independentRadiusSecondGradient z).1) (θ, 0) = 1 :=
    congrArg Prod.fst (independentRadiusSecondGradient_zero θ)
  rw [hbase]
  exact Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)

/-- The standard parameter-set projection tube and the
    positive second-gradient slice automatically provide the raw/canonical
    slope equality near every removable-radius base point. -/
theorem rawFrameSlope_uncurry_eventuallyEq_canonical_of_parameterSet
    (β B : ℝ) (hβ_small : β < 1 / 4)
    {θ : ℝ × ℝ × ℝ} (hθ : θ ∈ parameterSet β B) :
    Function.uncurry mixedIndependentRawFrameAngleSlopeAlongInput =ᶠ[𝓝 (θ, 0)]
      Function.uncurry canonicalFrameSlope := by
  have hdomain := mixedRawProjectionDomain_eventually β B hβ_small hθ
  have hGlo := secondGradientLow_eventually_pos θ
  have hcertificate : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      z.2 = 0 ∨ RawFrameSlopeData z.1 z.2 := by
    filter_upwards [hdomain, hGlo] with z hz hGloz
    rcases hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (RawFrameSlopeData.of_projectionDomain_and_gradient
        z.1 z.2 hz hGloz)
  exact rawFrameSlope_uncurry_eventuallyEq_canonical_of_cover hcertificate

/-- The parameter-set slope equality
restricts to the radius slice at a fixed parameter. -/
theorem rawFrameSlope_eventuallyEq_canonical_of_parameterSet
    (β B : ℝ) (hβ_small : β < 1 / 4)
    {θ : ℝ × ℝ × ℝ} (hθ : θ ∈ parameterSet β B) :
    mixedIndependentRawFrameAngleSlopeAlongInput θ =ᶠ[𝓝 (0 : ℝ)]
      canonicalFrameSlope θ := by
  exact (rawFrameSlope_uncurry_eventuallyEq_canonical_of_parameterSet
    β B hβ_small hθ).uncurry_slice

/-- The standard parameter-set projection tube
    transports the raw frame-angle evaluator to the canonical arctangent chart. -/
theorem rawFrameAngle_uncurry_eventuallyEq_canonical_of_parameterSet
    (β B : ℝ) (hβ_small : β < 1 / 4)
    {θ : ℝ × ℝ × ℝ} (hθ : θ ∈ parameterSet β B) :
    Function.uncurry
          (fun η r ↦ mixedIndependentRawFrameAngle η.1 r
            (2 + η.2.1 * η.1 * r) (1 + η.2.2 * η.1 * r)) =ᶠ[𝓝 (θ, 0)]
      Function.uncurry (fun η r ↦ Real.arctan (canonicalFrameSlope η r)) := by
  have hsl := rawFrameSlope_uncurry_eventuallyEq_canonical_of_parameterSet
    β B hβ_small hθ
  filter_upwards [hsl] with z hz
  change mixedIndependentRawFrameAngle z.1.1 z.2
      (2 + z.1.2.1 * z.1.1 * z.2)
      (1 + z.1.2.2 * z.1.1 * z.2) =
    Real.arctan (canonicalFrameSlope z.1 z.2)
  rw [mixedIndependentRawFrameAngleAlongInput_eq_arctan_slope]
  exact congrArg Real.arctan hz

/-- The parameter-set angle equality
restricts to the radius slice at a fixed parameter. -/
theorem rawFrameAngle_eventuallyEq_canonical_of_parameterSet
    (β B : ℝ) (hβ_small : β < 1 / 4)
    {θ : ℝ × ℝ × ℝ} (hθ : θ ∈ parameterSet β B) :
    (fun r ↦ mixedIndependentRawFrameAngle θ.1 r
      (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)) =ᶠ[𝓝 (0 : ℝ)]
      (fun r ↦ Real.arctan (canonicalFrameSlope θ r)) := by
  exact (rawFrameAngle_uncurry_eventuallyEq_canonical_of_parameterSet
    β B hβ_small hθ).uncurry_slice

/-- The parameter-set projection tube gives the
    canonical `[0, -3]` truncated germ for the raw frame-angle evaluator. -/
theorem rawFrameAngle_truncatedGerm_of_parameterSet
    (β B : ℝ) (hβ_small : β < 1 / 4) :
    IndependentRadiusTruncatedGerm
      (fun θ r ↦ mixedIndependentRawFrameAngle θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r))
      (parameterSet β B) 2
      (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) := by
  have hcanonical :
      IndependentRadiusTruncatedGerm
        (fun θ r ↦ Real.arctan (canonicalFrameSlope θ r))
        (parameterSet β B) 2
        (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) := by
    apply independentRadiusTruncatedGerm_of_arctan_zero_slope
      (f := canonicalFrameSlope) (K := parameterSet β B)
      (a := fun _θ ↦ (-3 : ℝ))
    · intro θ hθ
      exact (canonicalFrameSlope_analyticAt θ).contDiffAt
    · intro θ hθ
      exact canonicalFrameSlope_zero θ
    · intro θ hθ
      simpa only [iteratedDeriv_one] using
        (canonicalFrameSlope_contDiffAt_and_deriv θ).2
  exact observableScalarGerm_of_uncurry_eventuallyEq
    (fun θ hθ => rawFrameAngle_uncurry_eventuallyEq_canonical_of_parameterSet
      β B hβ_small hθ) hcanonical

/-- The parameter-set projection tube gives the
    canonical `[0, -3]` truncated germ for the raw relative-frame slope. -/
theorem rawFrameSlope_truncatedGerm_of_parameterSet
    (β B : ℝ) (hβ_small : β < 1 / 4) :
    IndependentRadiusTruncatedGerm
      (fun θ r ↦ mixedIndependentRawFrameAngleSlopeAlongInput θ r)
      (parameterSet β B) 2
      (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) := by
  have hcanonical :
      IndependentRadiusTruncatedGerm canonicalFrameSlope (parameterSet β B) 2
        (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) := by
    apply independentRadiusTruncatedGerm_of_twoDerivativeData
    · intro θ hθ
      exact (canonicalFrameSlope_analyticAt θ).contDiffAt
    · intro θ hθ
      exact canonicalFrameSlope_zero θ
    · intro θ hθ
      simpa only [iteratedDeriv_one] using
        (canonicalFrameSlope_contDiffAt_and_deriv θ).2
  exact observableScalarGerm_of_uncurry_eventuallyEq
    (fun θ hθ => rawFrameSlope_uncurry_eventuallyEq_canonical_of_parameterSet
      β B hβ_small hθ) hcanonical

/-- The same zero-radius or domain cover transports
    the raw frame-angle family through the canonical arctangent coordinate. -/
theorem rawFrameAngle_uncurry_eventuallyEq_canonical_of_domainCover
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : RawFrameSlopeDataOn D)
    {θ : ℝ × ℝ × ℝ}
    (hcover : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      z.2 = 0 ∨ D z.1 z.2) :
    Function.uncurry
          (fun η r ↦ mixedIndependentRawFrameAngle η.1 r
            (2 + η.2.1 * η.1 * r) (1 + η.2.2 * η.1 * r)) =ᶠ[𝓝 (θ, 0)]
      Function.uncurry (fun η r ↦ Real.arctan (canonicalFrameSlope η r)) := by
  have hcertificate : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      z.2 = 0 ∨ RawFrameSlopeData z.1 z.2 := by
    filter_upwards [hcover] with z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (data z.1 z.2 hz)
  exact rawFrameAngle_uncurry_eventuallyEq_canonical_of_cover hcertificate

/-- A domain-cover angle equality restricts
to the radius slice at a fixed parameter. -/
theorem rawFrameAngle_eventuallyEq_canonical_of_domainCover
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : RawFrameSlopeDataOn D)
    {θ : ℝ × ℝ × ℝ}
    (hcover : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      z.2 = 0 ∨ D z.1 z.2) :
    (fun r ↦ mixedIndependentRawFrameAngle θ.1 r
      (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)) =ᶠ[𝓝 (0 : ℝ)]
      (fun r ↦ Real.arctan (canonicalFrameSlope θ r)) := by
  exact (rawFrameAngle_uncurry_eventuallyEq_canonical_of_domainCover data hcover).uncurry_slice

/-
  The pointwise frame certificate and the canonical analytic germ are separate
  interfaces.  A neighborhood cover transfers the canonical germ to the raw angle
  by joint eventual equality in the arctangent chart.
-/

/-- A zero-radius/punctured raw-frame cover transports the
    canonical `[0, -3]` frame-angle germ to the physical raw evaluator. -/
theorem rawFrameAngle_truncatedGerm_of_domainCover
    {K : Set (ℝ × ℝ × ℝ)}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : RawFrameSlopeDataOn D)
    (hcover : ∀ θ, θ ∈ K →
      ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
        z.2 = 0 ∨ D z.1 z.2) :
    IndependentRadiusTruncatedGerm
      (fun θ r ↦ mixedIndependentRawFrameAngle θ.1 r
        (2 + θ.2.1 * θ.1 * r) (1 + θ.2.2 * θ.1 * r)) K 2
      (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) := by
  have hcanonical :
      IndependentRadiusTruncatedGerm
        (fun θ r ↦ Real.arctan (canonicalFrameSlope θ r)) K 2
        (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) := by
    apply independentRadiusTruncatedGerm_of_arctan_zero_slope
      (f := canonicalFrameSlope) (K := K) (a := fun _θ ↦ (-3 : ℝ))
    · intro θ hθ
      exact (canonicalFrameSlope_analyticAt θ).contDiffAt
    · intro θ hθ
      exact canonicalFrameSlope_zero θ
    · intro θ hθ
      simpa only [iteratedDeriv_one] using
        (canonicalFrameSlope_contDiffAt_and_deriv θ).2
  exact observableScalarGerm_of_uncurry_eventuallyEq
    (fun θ hθ => rawFrameAngle_uncurry_eventuallyEq_canonical_of_domainCover
      data (hcover θ hθ)) hcanonical

/-
  The slope itself is the tangent coordinate before applying the arctangent
  chart.  It has the same removable-radius transport, with coefficients obtained
  directly from the two-derivative germ interface.
-/

/-- A zero-radius/punctured raw-frame cover transports the
    canonical `[0, -3]` slope germ before applying the arctangent chart. -/
theorem rawFrameSlope_truncatedGerm_of_domainCover
    {K : Set (ℝ × ℝ × ℝ)}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : RawFrameSlopeDataOn D)
    (hcover : ∀ θ, θ ∈ K →
      ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
        z.2 = 0 ∨ D z.1 z.2) :
    IndependentRadiusTruncatedGerm
      (fun θ r ↦ mixedIndependentRawFrameAngleSlopeAlongInput θ r) K 2
      (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) := by
  have hcanonical :
      IndependentRadiusTruncatedGerm canonicalFrameSlope K 2
        (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) := by
    apply independentRadiusTruncatedGerm_of_twoDerivativeData
    · intro θ hθ
      exact (canonicalFrameSlope_analyticAt θ).contDiffAt
    · intro θ hθ
      exact canonicalFrameSlope_zero θ
    · intro θ hθ
      simpa only [iteratedDeriv_one] using
        (canonicalFrameSlope_contDiffAt_and_deriv θ).2
  exact observableScalarGerm_of_uncurry_eventuallyEq
    (fun θ hθ => rawFrameSlope_uncurry_eventuallyEq_canonical_of_domainCover
      data (hcover θ hθ)) hcanonical

/-- Along the mixed input, the physical frame-angle increment agrees with its raw normal form
jointly near radius zero at every point of the parameter set. -/
theorem physicalFrameAngle_uncurry_eventuallyEq_raw
    {β B : ℝ} :
    ∀ θ, θ ∈ parameterSet β B →
      Function.uncurry
          (fun η r ↦ (observableMap η.1 (input η r)).frameAngleIncrement) =ᶠ[𝓝 (θ, 0)]
        Function.uncurry
          (fun η r ↦ mixedIndependentRawFrameAngle η.1 r
            (2 + η.2.1 * η.1 * r) (1 + η.2.2 * η.1 * r)) := by
  intro θ _hθ
  refine Filter.Eventually.of_forall fun z ↦ ?_
  change (observableMap z.1.1 (input z.1 z.2)).frameAngleIncrement =
    mixedIndependentRawFrameAngle z.1.1 z.2
      (2 + z.1.2.1 * z.1.1 * z.2) (1 + z.1.2.2 * z.1.1 * z.2)
  rw [input_apply_pair z]
  exact mixedObservable_frameAngle_eq_independentRaw z.1.1 z.2
    (2 + z.1.2.1 * z.1.1 * z.2) (1 + z.1.2.2 * z.1.1 * z.2)

/-- A joint cover by the zero-radius locus and a domain with signed raw-frame slope data
gives the physical frame-angle germ with coefficients [0, -3]. -/
theorem physicalFrameAngleGerm_of_rawFrameDomainCover
    {β B : ℝ}
    {D : (ℝ × ℝ × ℝ) → ℝ → Prop}
    (data : RawFrameSlopeDataOn D)
    (hcover : ∀ θ, θ ∈ parameterSet β B →
      ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
        z.2 = 0 ∨ D z.1 z.2) :
    IndependentRadiusTruncatedGerm
      (fun θ r ↦ (observableMap θ.1 (input θ r)).frameAngleIncrement)
      (parameterSet β B) 2
      (fun n _θ ↦ (![0, -3] : Fin 2 → ℝ) n) := by
  have hraw := rawFrameAngle_truncatedGerm_of_domainCover
    (K := parameterSet β B) data hcover
  have hmap := physicalFrameAngle_uncurry_eventuallyEq_raw
    (β := β) (B := B)
  exact frameAngleGerm_of_uncurry_eventuallyEq hmap hraw

/-- For β < 1 / 4 and 0 ≤ B, the mixed parameter set has a common radius on which every
punctured point lies in the raw projection domain and has positive low second gradient. -/
theorem mixedRawProjectionDomain_and_secondGradient_uniformTube
    (β B : ℝ) (hβ_small : β < 1 / 4) (hB : 0 ≤ B) :
    ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
      r = 0 ∨
        (mixedRawProjectionDomain θ r ∧
          0 < (independentRadiusSecondGradient (θ, r)).1) := by
  obtain ⟨δDomain, hδDomain, hDomain⟩ :=
    mixedRawProjectionDomain_uniformTube β B hβ_small hB
  have hpointwise : ∀ θ, θ ∈ parameterSet β B →
      ∀ᶠ z : ℝ × (ℝ × ℝ × ℝ) in 𝓝 (0, θ),
        z.1 = 0 ∨ 0 < (independentRadiusSecondGradient (z.2, z.1)).1 := by
    intro θ _hθ
    rw [nhds_swap]
    change ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      z.2 = 0 ∨ 0 < (independentRadiusSecondGradient z).1
    filter_upwards [secondGradientLow_eventually_pos θ] with z hz
    exact Or.inr hz
  obtain ⟨δGradient, hδGradient, hGradient⟩ :=
    IsCompact.exists_pos_forall_of_eventually_nhds_zero
      (X := ℝ) (Y := ℝ × ℝ × ℝ)
      (P := fun r θ ↦ r = 0 ∨
        0 < (independentRadiusSecondGradient (θ, r)).1)
      (parameterSet_isCompact β B) hpointwise
  have hδ : 0 < min δDomain δGradient := lt_min hδDomain hδGradient
  refine ⟨min δDomain δGradient, hδ, ?_⟩
  intro θ hθ r hr
  have hrDomain : |r| < δDomain :=
    lt_of_lt_of_le hr (min_le_left δDomain δGradient)
  have hrGradient : |r| < δGradient :=
    lt_of_lt_of_le hr (min_le_right δDomain δGradient)
  have hDomainAt := hDomain θ hθ r hrDomain
  have hrGradientNorm : ‖r‖ < δGradient := by
    rwa [Real.norm_eq_abs]
  have hGradientAt := hGradient θ hθ r hrGradientNorm
  rcases hDomainAt with hz | hdomain
  · exact Or.inl hz
  · rcases hGradientAt with hz | hpositive
    · exact Or.inl hz
    · exact Or.inr ⟨hdomain, hpositive⟩

/-- For β < 1 / 4 and 0 ≤ B, every punctured point in a common radius tube about the mixed
parameter set has the signed raw-frame slope data. -/
theorem rawFrameSlopeData_uniformTube
    (β B : ℝ) (hβ_small : β < 1 / 4) (hB : 0 ≤ B) :
    ∃ δ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ →
      r = 0 ∨ RawFrameSlopeData θ r := by
  obtain ⟨δ, hδ, htube⟩ :=
    mixedRawProjectionDomain_and_secondGradient_uniformTube β B hβ_small hB
  refine ⟨δ, hδ, ?_⟩
  intro θ hθ r hr
  rcases htube θ hθ r hr with hz | hdata
  · exact Or.inl hz
  · exact Or.inr (RawFrameSlopeData.of_projectionDomain_and_gradient θ r
      hdata.1 hdata.2)

end DFP.TwoLeg.Mixed
