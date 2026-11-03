/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf

/-!
# Separated morphisms of sheaves on a chosen big fppf site

A sheaf morphism on `(Sch/S)_fppf` is separated when
it is representable by algebraic spaces and every scheme base change has
relatively closed-immersion diagonal.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigFppfSite

namespace Separated

end Separated

end AlgebraicGeometry.ChosenBigFppfSite
