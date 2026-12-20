/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasicoherent modules on schemes

Quasicoherent modules form the full subcategory cut out by mathlib's local
`SheafOfModules.IsQuasicoherent` predicate. This file records the closure properties at their
natural level of an arbitrary scheme; affine chapter statements are direct specializations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme

/-- The canonical object property of quasi-coherent module sheaves on a scheme.

This is the scheme-level owner used by generic object-property constructions.  The
`QCoh` namespace below provides the categorical view of its full subcategory. -/
@[stacks 01BE "scheme quasicoherent module property"]
abbrev quasiCoherentModuleProperty (X : Scheme.{u}) : ObjectProperty X.Modules :=
  SheafOfModules.isQuasicoherent X.ringCatSheaf

/-- The category of quasicoherent modules in Mathlib's `Scheme.Modules` presentation.

Although the objects agree with `RingedSpace.QCoh X.toRingedSpace`, the two ambient module
categories use distinct category instances. Keeping this full subcategory over `X.Modules`
lets the generic full-subcategory limit and colimit API apply definitionally. -/
@[stacks 01BE "scheme quasicoherent module category"]
abbrev QCoh (X : Scheme.{u}) :=
  (quasiCoherentModuleProperty X).FullSubcategory

namespace QCoh

/-- The inclusion of quasicoherent modules into all module sheaves. -/
@[stacks 01BE "scheme quasicoherent module inclusion"]
abbrev inclusion (X : Scheme.{u}) : QCoh X ⥤ X.Modules :=
  (quasiCoherentModuleProperty X).ι

end QCoh

namespace Modules

variable {X : Scheme.{u}}

section KernelCokernel

variable {F G : X.Modules} [F.IsQuasicoherent] [G.IsQuasicoherent]

end KernelCokernel

end Modules

end AlgebraicGeometry.Scheme
