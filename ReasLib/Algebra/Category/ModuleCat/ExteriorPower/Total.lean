/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import ReasLib.CategoryTheory.GradedObject.Total.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Total exterior powers of modules

Exterior powers form a naturally graded functor. Their total object is the coproduct of all
homogeneous degrees. This owner is independent of the comparison with the exterior algebra.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace ModuleCat.exteriorPower

variable {R : Type u} [CommRing R]

/-- Exterior powers assembled as a naturally graded functor. -/
@[stacks 01CF "graded exterior-power functor on modules"]
noncomputable def gradedFunctor :
    ModuleCat.{v} R ⥤ GradedObject ℕ (ModuleCat.{max u v} R) :=
  Functor.pi' fun n : ℕ ↦ ModuleCat.exteriorPower.functor R n

/-- The coproduct of all exterior powers, functorially in the module. -/
@[stacks 01CF "total exterior-power functor on modules"]
noncomputable def totalFunctor :
    ModuleCat.{v} R ⥤ ModuleCat.{max u v} R :=
  gradedFunctor (R := R) ⋙ GradedObject.Total.functor

end ModuleCat.exteriorPower
