/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.HomPresheaf.LocallySurjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homwise local surjectivity for morphisms of fibred categories

This file exposes the fixed-universe view of the universe-polymorphic
`CartesianBasedFunctor.Homwise.IsLocallySurjective` owner. Its pointwise readout uses the
unlifted canonical Hom-presheaf map available when both total categories have the same morphism
universe.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory.FiberedCategoryOver.Hom

variable {C : Type u} [Category.{v} C]
variable {X Y Z : FiberedCategoryOver.{u, v, uS, vS} C}

end CategoryTheory.FiberedCategoryOver.Hom
