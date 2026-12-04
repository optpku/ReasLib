/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Functors
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact

/-!
# Derived categories and étale module functors

This module reexports the derived category of sheaves of modules and the functor
setup for modules on the small and big étale sites. It also exports the functors
induced on derived categories by exact functors and the unbounded derived
adjunction associated to an exact left adjoint.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.Small
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open AlgebraicGeometry.StandardTopology.Big

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale.Module.Derived

variable {S T : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale.Module.Derived

end
