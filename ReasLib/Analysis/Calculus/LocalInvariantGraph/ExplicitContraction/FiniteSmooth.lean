/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Analysis/Calculus/LocalInvariantGraph/ExplicitContraction/FiniteSmooth.lean
-/

module

public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform

/-!
# Finite smoothness from bunching for cutoff graph transforms

A fixed small Lipschitz graph of a quantitative cutoff transform is globally
of class $C^ν$ if the contraction rate times the $r$th power of the inverse
center derivative bound is below one for each $1 ≤ r ≤ ν$.
The contraction gives existence of such a fixed graph.

A finite smoothness certificate transfers the resulting local invariance
equation to a map with the same germ as the cutoff model.
-/

public section

open scoped NNReal Topology

universe u

namespace LocalInvariantGraph

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {radius slope : ℝ≥0}

/-- For quantitative cutoff contraction data, every fixed small Lipschitz graph is globally
`C^ν` if the bunching inequality holds at each positive order through `ν`. -/
theorem GraphTransformContractionData.fixedGraph_contDiff_of_bunching
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : GraphTransformContractionData (X := X) (radius := radius) (slope := slope))
    (h_bunching : ∀ r, 1 ≤ r → r ≤ d.ν →
      LocalCutoff.GraphTransform.rate d.lower d.linearRate d.stableCenter d.stableFiber
        d.centerFiber slope * (d.lower : ℝ)⁻¹ ^ r < 1)
    (ζ : SmallLipschitzGraph X radius slope)
    (hζ_fixed :
      LocalCutoff.GraphTransform.map d.ν d.χ d.ρ d.L d.N d.lower d.linearRate
        d.stableBound d.stableCenter d.stableFiber d.hν d.h_center_smooth
        d.h_lower_pos d.h_lower d.hN_zero d.hL d.h_stable_bound
        d.h_stable_lipschitz d.h_radius d.h_slope ζ = ζ) :
    ContDiff ℝ d.ν (ζ : ℝ → X) := by
  refine LocalCutoff.GraphTransform.fixedPoint_contDiff
    d.ν d.χ d.ρ d.L d.N d.lower d.linearRate d.stableBound d.stableCenter
    d.stableFiber d.centerFiber d.hν d.hχ_smooth d.hχ_support d.hρ d.hN_smooth
    d.h_center_smooth d.h_lower_pos d.h_lower d.hN_zero d.hL d.h_linearRate
    d.h_stable_bound d.h_stable_lipschitz d.h_center_fiber d.h_radius d.h_slope
    d.h_rate ?_ ζ hζ_fixed
  intro r hr_one hr_ν
  apply NNReal.coe_lt_one.mp
  simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv] using h_bunching r hr_one hr_ν

/-- If the quantitative cutoff transform satisfies the bunching inequality at each positive
order through `ν`, it has a fixed small Lipschitz graph that is globally `C^ν`. -/
theorem GraphTransformContractionData.exists_contDiff_fixedGraph_of_bunching
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : GraphTransformContractionData (X := X) (radius := radius) (slope := slope))
    (h_bunching : ∀ r, 1 ≤ r → r ≤ d.ν →
      LocalCutoff.GraphTransform.rate d.lower d.linearRate d.stableCenter d.stableFiber
        d.centerFiber slope * (d.lower : ℝ)⁻¹ ^ r < 1) :
    ∃ ζ : SmallLipschitzGraph X radius slope,
      LocalCutoff.GraphTransform.map d.ν d.χ d.ρ d.L d.N d.lower d.linearRate
        d.stableBound d.stableCenter d.stableFiber d.hν d.h_center_smooth
        d.h_lower_pos d.h_lower d.hN_zero d.hL d.h_stable_bound
        d.h_stable_lipschitz d.h_radius d.h_slope ζ = ζ ∧
        ContDiff ℝ d.ν (ζ : ℝ → X) := by
  obtain ⟨ζ, hζ_fixed⟩ := d.exists_fixedGraph
  rw [GraphTransformContractionData.transform_apply] at hζ_fixed
  exact ⟨ζ, hζ_fixed, d.fixedGraph_contDiff_of_bunching h_bunching ζ hζ_fixed⟩

/-- Suppose the cutoff contraction data satisfy finite-order bunching and the cutoff model
has the center-stable block derivative at zero. Any map with the same germ at zero then
has a locally invariant graph that is `C^ν` at zero, passes through zero, and has zero
Fréchet derivative there. The explicit certificate supplies the global support, radius,
inverse-center, and Lipschitz bounds used by the graph transform. -/
theorem exists_invariantGraph_of_bunched_cutoff_germ
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : GraphTransformContractionData (X := X) (radius := radius) (slope := slope))
    (h_bunching : ∀ r, 1 ≤ r → r ≤ d.ν →
      LocalCutoff.GraphTransform.rate d.lower d.linearRate d.stableCenter d.stableFiber
        d.centerFiber slope * (d.lower : ℝ)⁻¹ ^ r < 1)
    (hS_deriv : HasFDerivAt
      (LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N)
      (LocalCutoff.centerStable d.L) (0, 0))
    (F : ℝ × X → ℝ × X)
    (hF_germ : F =ᶠ[𝓝 (0, 0)]
      LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N) :
    ∃ ζ : ℝ → X,
      ContDiffAt ℝ d.ν ζ 0 ∧
        ζ 0 = 0 ∧
          HasFDerivAt ζ (0 : ℝ →L[ℝ] X) 0 ∧
            (fun u ↦ (F (u, ζ u)).2) =ᶠ[𝓝 0] fun u ↦ ζ (F (u, ζ u)).1 := by
  refine exists_invariantGraph_of_cutoff_germ d hS_deriv ?_ F hF_germ
  intro ζ hζ_fixed
  rw [GraphTransformContractionData.transform_apply] at hζ_fixed
  exact (d.fixedGraph_contDiff_of_bunching h_bunching ζ hζ_fixed).contDiffAt

/-- Quantitative cutoff graph-transform data are finitely bunched when, for each positive
order `r` through `d.ν`, the contraction rate times the `r`th power of the reciprocal
of the center lower bound `d.lower` is less than one. -/
def GraphTransformContractionData.IsFinitelyBunched
    (d : GraphTransformContractionData (X := X) (radius := radius) (slope := slope)) : Prop :=
  ∀ r, 1 ≤ r → r ≤ d.ν →
    LocalCutoff.GraphTransform.rate d.lower d.linearRate d.stableCenter d.stableFiber
      d.centerFiber slope * (d.lower : ℝ)⁻¹ ^ r < 1

/-- A finite-smooth invariant graph certificate for cutoff contraction data `d` and a map
`F` records finite-order bunching, the center-stable block derivative of the cutoff map
at the origin, and agreement of `F` with the cutoff map as germs at the origin. -/
structure FiniteSmoothInvariantGraphCertificate
    (d : GraphTransformContractionData (X := X) (radius := radius) (slope := slope))
    (F : ℝ × X → ℝ × X) : Prop where
  bunching : d.IsFinitelyBunched
  centerStableDeriv : HasFDerivAt
    (LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N)
    (LocalCutoff.centerStable d.L) (0, 0)
  germ : F =ᶠ[𝓝 (0, 0)]
    LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N

/-- Transport a finite-smooth invariant graph certificate to another representative of the
same germ at the origin, with the cutoff contraction data fixed. -/
def FiniteSmoothInvariantGraphCertificate.congrGerm
    {d : GraphTransformContractionData (X := X) (radius := radius) (slope := slope)}
    {F G : ℝ × X → ℝ × X}
    (certificate : FiniteSmoothInvariantGraphCertificate d F)
    (hGF : G =ᶠ[𝓝 (0, 0)] F) : FiniteSmoothInvariantGraphCertificate d G :=
  ⟨certificate.bunching, certificate.centerStableDeriv, hGF.trans certificate.germ⟩

/-- For a complete finite-dimensional stable space, a finite-smooth invariant graph
certificate for `d` and `F` yields a graph through the origin that is `C^ν` at the origin,
has zero stable tangent there, and is locally forward invariant under `F`. -/
theorem exists_invariantGraph_of_finiteSmoothCertificate
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : GraphTransformContractionData (X := X) (radius := radius) (slope := slope))
    (F : ℝ × X → ℝ × X)
    (certificate : FiniteSmoothInvariantGraphCertificate d F) :
    ∃ ζ : ℝ → X,
      ContDiffAt ℝ d.ν ζ 0 ∧
        ζ 0 = 0 ∧
          HasFDerivAt ζ (0 : ℝ →L[ℝ] X) 0 ∧
            (fun u ↦ (F (u, ζ u)).2) =ᶠ[𝓝 0] fun u ↦ ζ (F (u, ζ u)).1 := by
  exact exists_invariantGraph_of_bunched_cutoff_germ d certificate.bunching
    certificate.centerStableDeriv F certificate.germ

end LocalInvariantGraph
