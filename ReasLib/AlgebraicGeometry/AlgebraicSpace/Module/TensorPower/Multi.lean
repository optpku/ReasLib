/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.CategoryTheory.Monoidal.InvertiblePower

/-!
# Finite families of tensor twists on algebraic spaces

Integral powers of a finite family of invertible modules act on a module by an
ordered tensor product. On locally Noetherian algebraic spaces this preserves coherence.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.TensorPower

end AlgebraicGeometry.AlgebraicSpace.Modules.TensorPower
