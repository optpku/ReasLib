/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Epi
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
public import ReasLib.CategoryTheory.Monoidal.Closed.Duality
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Determinant maps of finite locally free presentations

This file constructs the determinant map of a short exact presentation by finite locally free
modules. The source is defined for every virtual rank, using the zero object when the virtual
rank is negative. The target is the internal Hom from the first module's top exterior power to
the second module's top exterior power. Its comparison with the determinant-dual tensor target
is stated separately.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry SheafOfModules
open scoped AlgebraicGeometry ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.PresentationDeterminant

variable {X : LocallyRingedSpace.{u}} {S : ShortComplex X.Modules}

end AlgebraicGeometry.LocallyRingedSpace.PresentationDeterminant
