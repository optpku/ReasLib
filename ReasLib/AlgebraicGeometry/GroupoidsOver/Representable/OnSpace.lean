/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.GroupoidTarget

/-!
# Representing 2-fibre products by morphisms of algebraic spaces

A 2-fibre product of categories fibred in groupoids over `(Sch/S)_fppf` may be
compared with a morphism of algebraic spaces representing the apex and the base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicSpace
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
