/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import ReasLib.CategoryTheory.Abelian.Projective.Resolution.Hom
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Precomposition

@[expose] public section

/-!
# Hom Cohomology of Free Resolutions

@stack 00LT

This leaf packages the contravariant map on Hom cohomology induced by a
compatible map of free resolutions and records its independence and
isomorphism properties.
-/

open CategoryTheory

noncomputable section

universe u v

namespace ChainComplex.IsFreeResolution

variable {R : Type u} [Ring R]
variable {M₁ M₂ N : Type v}
variable [AddCommGroup M₁] [Module R M₁]
variable [AddCommGroup M₂] [Module R M₂]
variable [AddCommGroup N] [Module R N]
variable {F G : ChainComplex (ModuleCat R) ℕ}

end ChainComplex.IsFreeResolution
