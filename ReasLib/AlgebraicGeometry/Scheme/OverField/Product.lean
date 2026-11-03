/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Dimension.LocallyAlgebraic
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Product
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Product

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

/-- The dimension of a variety over a field, measured at its generic point. -/
noncomputable def dimension (X : SchemeOverField k) [Variety X] : ℕ :=
  Int.toNat (X.hom.relativeDimensionFunction (fun _ ↦ 0) (genericPoint X.left))

end AlgebraicGeometry.SchemeOverField

end
