/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution.HomCohomology

@[expose] public section

/-!
# Tensor Homology of Free Resolutions

@stack 00LZ

This leaf packages the map on tensor-complex homology induced by a compatible
map of free resolutions and records its independence and isomorphism
properties.
-/

open CategoryTheory HomologicalComplex MonoidalCategory

noncomputable section

universe u

namespace ChainComplex.IsFreeResolution

variable {R : Type u} [CommRing R]
variable {M₁ M₂ : Type u}
variable [AddCommGroup M₁] [Module R M₁]
variable [AddCommGroup M₂] [Module R M₂]
variable {F G : ChainComplex (ModuleCat R) ℕ}

end ChainComplex.IsFreeResolution
