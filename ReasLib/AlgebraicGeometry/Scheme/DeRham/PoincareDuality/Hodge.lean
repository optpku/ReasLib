/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.PoincareDuality.Forms
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Imports for Hodge cohomology duality over a field

This module pairs the imports for duality of differential forms with the
category of schemes over a field. These are the inputs for Hodge cohomology
duality on smooth proper equidimensional schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed TopologicalSpace
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {k : Type u} [Field k] (X : AlgebraicGeometry.SchemeOverField k) (d : ℕ)
variable [Nonempty X.left] [Smooth X.hom] [IsProper X.hom]
variable [EquidimensionalSpace X.left]

end AlgebraicGeometry.Scheme.DeRham
