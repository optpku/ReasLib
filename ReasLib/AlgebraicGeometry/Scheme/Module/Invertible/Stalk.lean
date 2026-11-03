/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Generic stalks of invertible scheme modules

The stalk of an invertible module at the generic point of an integral scheme is a
one-dimensional vector space.  This module chooses its canonical coordinate generator and
records its spanning and nonvanishing properties.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Invertible

variable {X : _root_.AlgebraicGeometry.Scheme.{u}}
  [_root_.AlgebraicGeometry.IsIntegral X]

end AlgebraicGeometry.Scheme.Modules.Invertible
