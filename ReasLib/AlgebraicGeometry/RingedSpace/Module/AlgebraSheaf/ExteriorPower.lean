/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Exterior powers of module sheaves on ringed spaces

The degree-`n` exterior power of a module sheaf is obtained by taking sectionwise exterior powers
of its underlying module presheaf and then sheafifying. The construction is exposed as a functor,
so maps and their functoriality are inherited from the generic presheaf owner. Multiplication and
the graded algebra live in focused downstream modules.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ExteriorPower

/-- The objectwise exterior power of sections over an open of `X`. -/
@[stacks 01CG "objectwise exterior power on a ringed space"]
abbrev obj {X : RingedSpace.{u}} (F : X.Modules) (n : ℕ)
    (U : (TopologicalSpace.Opens X)ᵒᵖ) : ModuleCat (X.presheaf.obj U) :=
  PresheafOfModules.ExteriorPower.obj X.presheaf F.val n U

end AlgebraicGeometry.RingedSpace.ExteriorPower

/- The scoped notation keeps the exterior degree visible without introducing a caret-based
custom superscript syntax. -/

