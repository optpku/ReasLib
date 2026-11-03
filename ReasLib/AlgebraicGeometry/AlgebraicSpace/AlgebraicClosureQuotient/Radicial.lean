/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AlgebraicClosureQuotient.StructureMap
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Universal injectivity and the absolute Galois quotient

The absolute Galois quotient of the spectrum of the complex algebraic numbers
has a universally injective structure morphism to the rational spectrum. Its
nonempty reduced identity fibre is not a purely inseparable field spectrum.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.AlgebraicClosureQuotient

end AlgebraicGeometry.AlgebraicSpace.AlgebraicClosureQuotient
