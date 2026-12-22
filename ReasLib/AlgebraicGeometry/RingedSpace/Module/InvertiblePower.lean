/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.CategoryTheory.Monoidal.InvertiblePower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Integral tensor powers of invertible module sheaves

The canonical owner is the integer power of the tensor-right autoequivalence, evaluated at the
structure module. The monoidal structure is inferred from the ringed-site tensor owner.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

namespace InvertiblePower

end InvertiblePower

/- Textbook notation for integral tensor powers of invertible module sheaves. -/
scoped[AlgebraicGeometry] infixr:80 " ^⊗ " =>
  AlgebraicGeometry.RingedSpace.InvertiblePower.sheaf

end AlgebraicGeometry.RingedSpace

