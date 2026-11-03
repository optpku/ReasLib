/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Basic
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sections
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections

/-!
# Abelian-valued derived global sections of modules on algebraic spaces

Forgetting the `Γ(X, 𝒪_X)`-module structure puts `RΓ(X, -)` in the single category
`D(Ab.{u})`, so derived global sections on different algebraic spaces can be compared.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace.Modules

namespace moduleDerivedGlobalSectionsAb

end moduleDerivedGlobalSectionsAb

end AlgebraicGeometry.AlgebraicSpace.Modules
