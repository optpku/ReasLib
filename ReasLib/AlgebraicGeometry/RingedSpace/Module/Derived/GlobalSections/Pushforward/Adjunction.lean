/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Change of space through the scalar-extension adjunction

The canonical change-of-space map is linear over `Γ(Y, 𝒪_Y)` after restricting the scalars
on its target.  Its adjoint is a genuinely `Γ(X, 𝒪_X)`-linear map whose source is derived
extension of scalars.  Keeping both forms prevents the semilinear textbook notation from being
misread as an action of `Γ(X, 𝒪_X)` on `RΓ(Y, G)` itself.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Adjoint

variable {X Y : RingedSpace.{u}}

/-- The homomorphism on global section rings induced by a morphism of ringed spaces. -/
@[stacks 01F9 "global-section scalar map", stacks 01FD "global-section scalar map"]
abbrev scalarMap (f : X ⟶ Y) :
    globalSectionsRing Y →+* globalSectionsRing X :=
  (sectionsMapOnOpen f ⊤).hom

end AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Adjoint
