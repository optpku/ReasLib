/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.EtaleOver

/-!
# Affine étale slice of a formal algebraic space

The category of morphisms `φ : U ⟶ Y` of affine formal algebraic spaces that
are representable by algebraic spaces and étale is the full subcategory of the
étale slice `etaleComma Y` on domains that admit a directed affine thickening
presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.MorphismProperty
open AlgebraicGeometry.FormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.AffineFormalAlgebraicSpace
