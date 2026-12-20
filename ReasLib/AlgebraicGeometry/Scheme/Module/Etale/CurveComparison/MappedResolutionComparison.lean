/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Applying a coefficient functor to an injective resolution

`ActualMappedResolution.complex` applies a coefficient functor between
abelian categories to the cochain complex of an injective resolution.
Its terms and differentials are the images of those of the original
resolution. The resulting complex is the input for comparing the mapped
resolution with an injective resolution of the image object.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe vC uC vD uD

namespace ActualMappedResolution
variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
variable [Abelian C] [Abelian D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {M : C} (I : InjectiveResolution M) (J : InjectiveResolution (F.obj M))

/-- Apply the actual exact coefficient functor to the source resolution. -/
abbrev complex : CochainComplex D ℕ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex

end ActualMappedResolution
