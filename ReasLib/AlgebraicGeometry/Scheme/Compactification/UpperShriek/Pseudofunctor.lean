/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Composition
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete

/-!
# The upper-shriek pseudofunctor

This module packages coherent explicit choices of compactifications and bounded-below
right-adjoint models into a contravariant `Cat`-valued pseudofunctor.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

open Compactification.Of

namespace UpperShriekAssignment

end UpperShriekAssignment

end AlgebraicGeometry.Scheme
