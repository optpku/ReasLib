/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Local
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Extension
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.LocalEquivalence

/-!
# Hom-presheaf extensions for morphisms of fibered categories

This file is the fibered-category interface to the generic extension API for
strong transformations.  It keeps the hypotheses at the Hom-presheaf and
prestack levels, without imposing stackification or essential-surjectivity
conditions which are irrelevant to extending morphisms between image objects.

The Homwise local-equivalence predicate is the fixed-universe view of the
canonical owner `CartesianBasedFunctor.Homwise.IsLocalEquivalence`; the
generic strong-transformation extension is reached through the bridge
`Homwise.IsLocalEquivalence.toStrongTrans`.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open Opposite

namespace FiberedCategoryOver.Hom

variable {C : Type u} [Category.{v} C]
variable {X Y Z : FiberedCategoryOver.{u, v, uS, vS} C}
variable {J : GrothendieckTopology C}

end FiberedCategoryOver.Hom

end CategoryTheory
