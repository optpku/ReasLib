/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Symmetric powers of module sheaves on ringed spaces

The degree-`n` symmetric power of a module sheaf is obtained by taking sectionwise symmetric
powers of its underlying module presheaf and then sheafifying. The construction is exposed as a
degreewise functor. Multiplication, the graded algebra, and local properties live in focused
downstream modules.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.SymmetricPower

/-- The objectwise symmetric power of sections over an open of `X`. -/
@[stacks 01CG "objectwise symmetric power on a ringed space"]
abbrev obj {X : RingedSpace.{u}} (F : X.Modules) (n : ℕ)
    (U : (TopologicalSpace.Opens X)ᵒᵖ) : ModuleCat (X.presheaf.obj U) :=
  PresheafOfModules.SymmetricPower.obj X.presheaf F.val n U

end AlgebraicGeometry.RingedSpace.SymmetricPower

