/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorAlgebra.Multiplication.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Exterior-algebra sheaves on ringed spaces

This file is the ringed-space specialization of the exterior-algebra owner for arbitrary
commutative ringed sites.  It preserves the established names and notation while delegating all
sectionwise data and functoriality to reusable lower layers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ExteriorAlg

variable {X : RingedSpace.{u}}

/-- The objectwise exterior algebra on sections of a module sheaf. -/
abbrev obj (F : X.Modules) (U : (Opens X)ᵒᵖ) :
    ModuleCat (X.presheaf.obj U) :=
  PresheafOfModules.ExteriorAlgebra.obj X.presheaf F.val U

end AlgebraicGeometry.RingedSpace.ExteriorAlg

