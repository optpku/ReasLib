/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Closed embeddings of real normed spaces by affine maps

An injective affine map from a finite-dimensional real normed space into any real
normed space is a closed embedding. Its linear part is an injective linear map,
hence a closed embedding, and the affine map is obtained by translating by its
value at zero.
-/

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
