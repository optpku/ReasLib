/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.InternalHom.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Monoidal

/-!
# Derived sheaf internal Hom on a ringed space

The module category of the opens ringed site is the native module category of the ringed
space. This specialization reuses the actual sheaf-valued bifunctor and its shift matrices;
it does not select a monoidal or closed structure on the derived category.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Pretriangulated.Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.InternalHom

variable (X : RingedSpace.{u})

end AlgebraicGeometry.RingedSpace.ModuleDerived.InternalHom
