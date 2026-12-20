/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ContractionData
import ReasLib.Analysis.Calculus.LocalInvariantGraph.Germ
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.Tangent

/-!
# Invariant graphs from explicit cutoff contractions

The quantitative cutoff graph transform supplies a fixed Lipschitz graph.
If fixed graphs are `C^ν` at the origin and the cutoff map has the center-stable
block derivative there, the fixed graph passes through the origin and has
zero Fréchet derivative. The local invariance equation transfers to maps
with the same germ at the origin.

The block derivative follows when the rescaled cutoff is differentiable at
zero and the nonlinear remainder has zero value and derivative there.
-/

public section

noncomputable section

open Filter
open scoped NNReal Topology

universe u

namespace LocalInvariantGraph

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {radius slope : ℝ≥0}

/-- For quantitative cutoff graph-transform data, assume the cutoff map has the center-stable
block derivative at the origin and every fixed graph is `C^ν` there. Then there is a locally
invariant graph of class `C^ν` at the origin that passes through zero and has zero Fréchet
derivative there. -/
theorem exists_invariantGraph_of_explicit_contraction
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : GraphTransformContractionData (X := X) (radius := radius) (slope := slope))
    (hF_deriv : HasFDerivAt
      (LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N)
      (LocalCutoff.centerStable d.L) (0, 0))
    (hregular : ∀ ζ : SmallLipschitzGraph X radius slope,
      d.transform ζ = ζ → ContDiffAt ℝ d.ν (ζ : ℝ → X) 0) :
    ∃ ζ : ℝ → X,
      ContDiffAt ℝ d.ν ζ 0 ∧
        ζ 0 = 0 ∧
          HasFDerivAt ζ (0 : ℝ →L[ℝ] X) 0 ∧
            (fun u ↦ (LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N
              (u, ζ u)).2) =ᶠ[𝓝 0] fun u ↦
              ζ (LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N
                (u, ζ u)).1 := by
  obtain ⟨ζ, hζ_fixed⟩ := d.exists_fixedGraph
  have hζ_smooth : ContDiffAt ℝ d.ν (ζ : ℝ → X) 0 := hregular ζ hζ_fixed
  have hF_zero : LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N (0, 0) = (0, 0) := by
    have hN : d.N (0, 0) = 0 := d.hN_zero
    simp only [LocalCutoff.centerStableLinearize_apply, LocalCutoff.centerStable_apply,
      hN, smul_zero, add_zero, map_zero]
  have hzero_lt_two : (0 : ℕ) < 2 := by norm_num
  have hν_pos : 0 < d.ν := hzero_lt_two.trans_le d.hν
  have hν_ne : d.ν ≠ 0 := Nat.ne_of_gt hν_pos
  have hζ_deriv : HasFDerivAt (ζ : ℝ → X) (fderiv ℝ ζ 0) 0 := by
    exact (hζ_smooth.differentiableAt (Nat.cast_ne_zero.mpr hν_ne)).hasFDerivAt
  have hlinearRate_real : (d.linearRate : ℝ) < 1 := by
    exact_mod_cast d.h_linearRate
  have hL : ‖d.L‖ < 1 := d.hL.trans_lt hlinearRate_real
  have hinvariant :
      (fun u ↦ (LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N
        (u, ζ u)).2) =ᶠ[𝓝 0] fun u ↦
          ζ (LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N
            (u, ζ u)).1 := by
    filter_upwards [] with u
    have hpoint := d.fixedGraph_invariant ζ hζ_fixed u
    rw [LocalCutoff.CenterProjection.map_apply] at hpoint
    exact hpoint.symm
  have htangent := tangent_zero_of_centerStable_invariant
    ζ (fderiv ℝ ζ 0)
    (LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N)
    d.L (SmallLipschitzGraph.zero_apply ζ) hζ_deriv hF_zero hF_deriv hinvariant hL
  refine ⟨ζ, hζ_smooth, SmallLipschitzGraph.zero_apply ζ, htangent, ?_⟩
  exact hinvariant

/-- Given quantitative cutoff graph-transform data, the center-stable derivative of the
cutoff model at zero, and `C^ν` regularity of its fixed graphs there, any map with the
same germ at zero has a locally invariant `C^ν` graph through zero with zero derivative. -/
theorem exists_invariantGraph_of_cutoff_germ
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : GraphTransformContractionData (X := X) (radius := radius) (slope := slope))
    (hS_deriv : HasFDerivAt
      (LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N)
      (LocalCutoff.centerStable d.L) (0, 0))
    (hregular : ∀ ζ : SmallLipschitzGraph X radius slope,
      d.transform ζ = ζ → ContDiffAt ℝ d.ν (ζ : ℝ → X) 0)
    (F : ℝ × X → ℝ × X)
    (hF_germ : F =ᶠ[𝓝 (0, 0)]
      LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N) :
    ∃ ζ : ℝ → X,
      ContDiffAt ℝ d.ν ζ 0 ∧
        ζ 0 = 0 ∧
          HasFDerivAt ζ (0 : ℝ →L[ℝ] X) 0 ∧
            (fun u ↦ (F (u, ζ u)).2) =ᶠ[𝓝 0] fun u ↦ ζ (F (u, ζ u)).1 := by
  obtain ⟨ζ, hζ_smooth, hζ_zero, hζ_deriv, hS_invariant⟩ :=
    exists_invariantGraph_of_explicit_contraction d hS_deriv hregular
  have hF_germ' : F =ᶠ[𝓝 (0, ζ 0)]
      LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N := by
    simpa only [hζ_zero] using hF_germ
  exact ⟨ζ, hζ_smooth, hζ_zero, hζ_deriv,
    invariantGraph_congr_germ hζ_smooth.continuousAt hF_germ' hS_invariant⟩

/-- If the rescaled cutoff is differentiable at zero and the nonlinear remainder has zero
value and zero Fréchet derivative there, the cutoff model has the center-stable block
derivative at zero. -/
theorem GraphTransformContractionData.hasFDerivAt_centerStableLinearize_of_zeroDerivative
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : GraphTransformContractionData (X := X) (radius := radius) (slope := slope))
    (hχ : DifferentiableAt ℝ
      (fun x : ℝ × X ↦ d.χ (d.ρ⁻¹ • x)) 0)
    (hN : HasFDerivAt d.N (0 : (ℝ × X) →L[ℝ] (ℝ × X)) 0)
    (hN_zero : d.N 0 = 0) :
    HasFDerivAt
      (LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N)
      (LocalCutoff.centerStable d.L) (0, 0) := by
  have hlinearize : LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N =
      LocalCutoff.linearize d.χ d.ρ (LocalCutoff.centerStable d.L) d.N := by
    funext x
    rw [LocalCutoff.centerStableLinearize_apply, LocalCutoff.linearize_apply]
  rw [hlinearize]
  simpa only [Prod.mk_zero_zero] using
    LocalCutoff.hasFDerivAt_linearize_zero d.χ d.ρ (LocalCutoff.centerStable d.L)
      d.N hχ hN hN_zero

/-- A map with the same germ as the cutoff model at zero has a locally invariant `C^ν`
graph through zero with zero derivative, provided the fixed graphs have the stated
regularity, the rescaled cutoff is differentiable there, and the nonlinear remainder
has zero value and zero derivative there. -/
theorem exists_invariantGraph_of_zeroDerivative_cutoff_germ
    [CompleteSpace X] [FiniteDimensional ℝ X]
    (d : GraphTransformContractionData (X := X) (radius := radius) (slope := slope))
    (hχ : DifferentiableAt ℝ
      (fun x : ℝ × X ↦ d.χ (d.ρ⁻¹ • x)) 0)
    (hN : HasFDerivAt d.N (0 : (ℝ × X) →L[ℝ] (ℝ × X)) 0)
    (hN_zero : d.N 0 = 0)
    (hregular : ∀ ζ : SmallLipschitzGraph X radius slope,
      d.transform ζ = ζ → ContDiffAt ℝ d.ν (ζ : ℝ → X) 0)
    (F : ℝ × X → ℝ × X)
    (hF_germ : F =ᶠ[𝓝 (0, 0)]
      LocalCutoff.centerStableLinearize d.χ d.ρ d.L d.N) :
    ∃ ζ : ℝ → X,
      ContDiffAt ℝ d.ν ζ 0 ∧
        ζ 0 = 0 ∧
          HasFDerivAt ζ (0 : ℝ →L[ℝ] X) 0 ∧
            (fun u ↦ (F (u, ζ u)).2) =ᶠ[𝓝 0] fun u ↦ ζ (F (u, ζ u)).1 := by
  exact exists_invariantGraph_of_cutoff_germ d
    (d.hasFDerivAt_centerStableLinearize_of_zeroDerivative hχ hN hN_zero)
    hregular F hF_germ

end LocalInvariantGraph
