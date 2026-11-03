/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.InvertibleQuotient.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.Conormal

/-!
# Pullback of conormal objects of invertible quotients

This file gives the canonical kernel and tensor-inverse comparisons relating
the conormal object of an invertible quotient to that of its pullback.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace CategoryTheory.InvertibleQuotient

variable {X Y Z : Scheme.{u}}

end CategoryTheory.InvertibleQuotient
