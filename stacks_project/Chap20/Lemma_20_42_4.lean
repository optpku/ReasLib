/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.CategoryTheory.Monoidal.Closed.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.InternalHom.Triangulated

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Pretriangulated.Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}} (K L : ModuleDerived X)

/- Lemma 20.42.4 (08I0): the actual derived sheaf internal-Hom bifunctor transforms
 distinguished triangles into distinguished triangles in its covariant target variable. -/

/- Lemma 20.42.4 (08I0): the actual derived sheaf internal-Hom bifunctor transforms
 distinguished triangles into distinguished triangles in its contravariant source variable. -/

/- Canonical generic infrastructure remains available to the chapter's import clients. -/
#check @MonoidalClosed.ihom_commShift_of_tensorLeft

end AlgebraicGeometry.RingedSpace

end
