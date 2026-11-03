/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.LocalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject

/-!
# Quasi-coherent ideal subobjects
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSubobject

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.IdealSubobject

namespace AlgebraicGeometry.Scheme.Modules.IdealSubobject

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules.IdealSubobject

namespace AlgebraicGeometry.Scheme.IdealSheafData

end AlgebraicGeometry.Scheme.IdealSheafData
