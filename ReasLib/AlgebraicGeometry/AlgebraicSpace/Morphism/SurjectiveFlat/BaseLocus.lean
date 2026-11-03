/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.BaseLocus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective

/-!
# Surjective-and-flat base loci of morphisms of algebraic spaces

The intersection of the flat base locus with the locus whose fibres lie in
the image gives a concrete open subspace of the base. A test morphism factors
through this open precisely when the induced morphism is surjective and flat.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SurjectiveFlat

end AlgebraicGeometry.AlgebraicSpace.SurjectiveFlat
