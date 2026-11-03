/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertibleQuotient.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Kernel
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Limits
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.Conormal

/-! # Conormal objects of invertible quotients under base change -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalCategory.isInvertibleObject
open CategoryTheory.InvertibleQuotient

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient
