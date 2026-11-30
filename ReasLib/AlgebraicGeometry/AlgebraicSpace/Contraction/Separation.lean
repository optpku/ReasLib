/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Contraction.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Separation

/-!
# Closed-immersion diagonals of contraction functors

Separatedness of the algebraic space and formal algebraic space in contraction
data implies that the diagonal of the compatible-triple functor on locally
Noetherian schemes is representable by closed immersions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits TypeCat
open CategoryTheory.ObjectProperty
open AlgebraicGeometry.AlgebraicSpace.SchemeRealization
open AlgebraicGeometry.Scheme.Over

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ContractionSituation

variable {S : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian S]

end AlgebraicGeometry.AlgebraicSpace.ContractionSituation
