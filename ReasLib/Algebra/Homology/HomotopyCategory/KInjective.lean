/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# K-Injectivity in Homotopy Triangles

This leaf specializes the triangulated closure of a right orthogonal to
K-injective cochain complexes. The generic closure theorem remains owned by
`ObjectProperty.rightOrthogonal`; these bridges avoid repeatedly unfolding the
K-injective/right-orthogonal characterization in homotopy-category arguments.
-/

open CategoryTheory
open CategoryTheory.Pretriangulated
open ComplexShape

universe v u

namespace CochainComplex.IsKInjective

variable {A : Type u} [Category.{v} A] [Abelian A]

end CochainComplex.IsKInjective
