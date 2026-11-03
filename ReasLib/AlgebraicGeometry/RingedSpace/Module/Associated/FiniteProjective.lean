/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import ReasLib.Algebra.Category.ModuleCat.FiniteProjective
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Retract
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.Presentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Free
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite projective modules and associated module sheaves

Associated sheaves carry finite projective modules to retracts of finite free module sheaves.
For the identity map on the global-sections ring, this restriction is adjoint to global sections
and gives an equivalence of the corresponding full subcategories.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Associated.FiniteProjective

end AlgebraicGeometry.RingedSpace.Module.Associated.FiniteProjective
