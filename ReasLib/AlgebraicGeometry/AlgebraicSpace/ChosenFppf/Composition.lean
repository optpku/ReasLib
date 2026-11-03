/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf

/-!
# Composition of morphisms representable by algebraic spaces

Representability by algebraic spaces is stable under composition of sheaf
morphisms on a chosen big fppf site.
-/

@[expose] public section

universe u v

open CategoryTheory AlgebraicGeometry Limits MorphismProperty ChosenBigFppfSite

namespace AlgebraicGeometry.ChosenBigFppfSite

end AlgebraicGeometry.ChosenBigFppfSite
