/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Coproduct


/-!
# Imports for coproduct summands on fppf sites

This module re-exports categorical products and the imports for coproducts on
fppf sites. Those imports provide open and closed immersions of schemes,
relative representability, and sheaves on slice sites.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty
open Functor.relativelyRepresentable

noncomputable section

universe u v

namespace AlgebraicGeometry

end AlgebraicGeometry
