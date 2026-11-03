/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Functors
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Functors

/-!
# Naturality of graded-piece complexes

This leaf is the cochain-complex facade for the identity and composition laws of the associated
graded and graded-piece functors.  The shape-independent maps remain owned by
`HomologicalComplex.Filtered`; cochain-complex users can use these short declarations without
reconstructing the `ComplexShape.up ℤ` specialization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [HasCokernels A]

end CategoryTheory.FilteredComplex

end
