/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Comparison
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map
public import ReasLib.RingTheory.Valuation.Extension

/-!
# Lifting valuation rings through flat morphisms of algebraic stacks

A flat morphism of algebraic stacks lifts a valuation-ring point of the target
after an extension of valuation rings, provided the closed point of the source
spectrum lands in the image of the map on points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Flat

end AlgebraicGeometry.AlgebraicStack.Flat
