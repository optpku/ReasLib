/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Scheme slices as a pseudofunctor

Pullback along a morphism of schemes gives the contravariant pseudofunctor whose fibre over
`X` is the slice category `Over X`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped CategoryTheory.Bicategory

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
