/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower.Multiplication

/-!
# Comparisons for tensor powers of module sheaves

This leaf owns the canonical recursive comparisons between nonnegative tensor powers. It is
independent of global sections, invertibility, and graded constructions. The canonical names live
in `RingedSpace.TensorPower`; the former root names are deprecated compatibility aliases.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.TensorPower

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.TensorPower

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace

