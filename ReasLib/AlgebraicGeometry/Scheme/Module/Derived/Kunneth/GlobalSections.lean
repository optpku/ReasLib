/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.CategoryTheory.Adjunction.RelativeCupProduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth

/-!
# The derived Künneth morphism and global sections

This module re-exports the scheme Künneth imports together with derived global
sections, pullback, and the derived tensor bifunctor for modules on ringed spaces.
The relative cup-product import supplies the tensor map on a right adjoint,
obtained by transposing the left adjoint's tensor comparison and the counits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Kunneth

end AlgebraicGeometry.Scheme.Modules.Kunneth

end
