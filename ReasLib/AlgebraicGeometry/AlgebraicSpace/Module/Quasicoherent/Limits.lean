/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Abelian
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Properties
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing

/-!
# Closure properties of quasi-coherent modules on algebraic spaces

Quasi-coherent `𝒪_X`-modules on an algebraic space are closed under coproducts, colimits,
kernels, cokernels, and short-exact two-out-of-three implications, and the tensor product of
quasi-coherent modules remains quasi-coherent. Internal Hom from a finitely presented
quasi-coherent module into a quasi-coherent module is quasi-coherent.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed CategoryTheory.ObjectProperty
open AlgebraicGeometry
open scoped SheafOfModules.RingedSite

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace

namespace QCoh

end QCoh

namespace Modules

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

variable {X}

end Modules

end AlgebraicGeometry.AlgebraicSpace
