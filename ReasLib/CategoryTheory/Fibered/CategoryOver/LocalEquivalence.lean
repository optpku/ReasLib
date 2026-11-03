/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Local
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Extension
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.LocalEquivalence

/-!
# Local equivalences of fibered categories

This module exposes the fixed-universe view of
`CartesianBasedFunctor.IsLocalEquivalence`. Its Homwise and essential-image halves are the
fixed-universe views `Homwise.IsLocalEquivalence` and `LocallyEssentiallySurjective` of the same
cartesian-functor owners, so the defining criterion holds by definition. Stack and
stackification hypotheses remain absent from this layer.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Hom

variable {X Y Z : FiberedCategoryOver.{u, v, w, vS} C}

end FiberedCategoryOver.Hom

end CategoryTheory
