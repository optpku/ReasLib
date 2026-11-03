/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricAlgebra.Multiplication.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Symmetric-algebra sheaves on ringed spaces

The ringed-space API is a thin specialization of the symmetric-algebra functor on an arbitrary
commutative ringed site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.SymmetricAlg

variable {X : RingedSpace.{u}}

/-- The symmetric algebra of the module of sections over an open set. -/
abbrev obj (F : X.Modules) (U : (TopologicalSpace.Opens X)ᵒᵖ) :
    ModuleCat (X.presheaf.obj U) :=
  PresheafOfModules.SymmetricAlgebra.obj X.presheaf F.val U

end AlgebraicGeometry.RingedSpace.SymmetricAlg

