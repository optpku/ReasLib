/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FirstOrder
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Immersion

/-!
# First-order thickenings of groupoid fibrations

A representable morphism of groupoid fibrations is a first-order thickening
when every scheme-slice representing morphism is a first-order thickening
of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

namespace IsFirstOrderThickening

end IsFirstOrderThickening

end AlgebraicGeometry.Groupoids.Hom

