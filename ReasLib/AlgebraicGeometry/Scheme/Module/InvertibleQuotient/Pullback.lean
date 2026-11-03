/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.IsoClass

/-!
# Pullback of invertible quotients

Invertible quotients of scheme modules and their compatible-isomorphism classes
pull back along morphisms of schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.InvertibleQuotient

variable {X Y Z : Scheme.{u}}

end CategoryTheory.InvertibleQuotient
