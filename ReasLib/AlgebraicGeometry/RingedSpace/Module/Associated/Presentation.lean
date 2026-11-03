/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.Morphism
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point.Free
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Free
public import ReasLib.Algebra.Module.FiniteFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.HomCongr
import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated module sheaves from free presentations

A presentation is expressed categorically as a cokernel of a morphism between ordinary free
modules. The comparison with free module sheaves is isolated first; the presentation theorem is
then a composition of cokernel invariance and preservation of cokernels by the associated-module
functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Associated

variable {X : RingedSpace.{u}} {R : Type u} [CommRing R]

namespace Presentation

namespace toAssociated

end toAssociated

end Presentation

end AlgebraicGeometry.RingedSpace.Module.Associated
