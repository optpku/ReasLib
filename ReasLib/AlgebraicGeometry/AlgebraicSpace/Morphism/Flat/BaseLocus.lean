/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.Locus.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed

/-!
# Flat base loci of morphisms of algebraic spaces

For a triangle `X ⟶ Y ⟶ Z`, the complement of the image of the nonflat
locus is an open subspace of `Z` under finite presentation, flatness,
closedness, and finite type hypotheses. A test morphism factors through
this open precisely when the induced morphism after base change is flat.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Flat

end AlgebraicGeometry.AlgebraicSpace.Flat
