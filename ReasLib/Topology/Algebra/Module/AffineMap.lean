module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

open Topology

/-- An injective affine map from a finite-dimensional real normed space into a real normed
space is a closed embedding. -/
theorem AffineMap.isClosedEmbedding_of_injective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) :
    IsClosedEmbedding (fun x => f x) := by
  have hlin : Function.Injective f.linear := f.linear_injective_iff.mpr hf
  have hker : LinearMap.ker f.linear = ⊥ := LinearMap.ker_eq_bot.mpr hlin
  have hlinear : IsClosedEmbedding f.linear := LinearMap.isClosedEmbedding_of_injective hker
  have htranslate : IsClosedEmbedding (fun y : F => y + f 0) :=
    (Homeomorph.addRight (f 0)).isClosedEmbedding
  change IsClosedEmbedding (f : E → F)
  rw [AffineMap.decomp f]
  exact htranslate.comp hlinear
