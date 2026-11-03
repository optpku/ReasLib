/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.DisjointClosedSubschemes
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u v

/- Exercise 111.37.9: for a graded ring `𝒜`, disjoint closed subschemes of `Proj 𝒜` given by
closed immersions `i : Z ⟶ Proj 𝒜` and `i' : Z' ⟶ Proj 𝒜`, and an isomorphism `φ : Z ⟶ Z'`,
every point `z : Z` lies in an affine open `U ⊆ Proj 𝒜` such that `i z ∈ U`, `i' (φ z) ∈ U`,
and `φ ''ᵁ (i ⁻¹ᵁ U) = i' ⁻¹ᵁ U`. -/

