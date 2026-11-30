/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.Sieves.Basic
public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality
public import Mathlib.CategoryTheory.Sites.Sieves.Presheaf
public import Mathlib.CategoryTheory.Sites.Sieves.Presieve
public import Mathlib.CategoryTheory.Sites.Sieves.Shrink
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.InfinitesimalNeighbourhood.Transition
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Completion

/-!
# Completion of an algebraic space along a closed subspace

The completion `completionAlongSubspace i` of an algebraic space `X` along a
closed immersion `i : Z ⟶ X` is the fppf sheaf of morphisms into `X` that
fppf-locally factor through some infinitesimal neighbourhood
`Hom.InfinitesimalNeighbourhood.space i n = V(I^{n+1})`. This is the colimit of
the nested closed subspaces `Z_n` in fppf sheaves, not the presheaf of morphisms
that factor through a single neighbourhood globally.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TypeCat
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace completionAlongSubspace

end completionAlongSubspace

/- The named infinitesimal stage mapped into the generic completion owner. -/

end AlgebraicGeometry.AlgebraicSpace
