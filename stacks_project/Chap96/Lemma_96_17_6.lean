/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.LowerShriek
import StacksCheckRecall

/-!
# Lower shriek of modules on categories fibred in groupoids

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` has a left
adjoint `f_!` to inverse image on modules. If the 1-morphism is faithful and
the source has equalizers, then `f_!` is exact and inverse image preserves
injective modules, for every standard topology `τ`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

variable {X Y : GroupoidsOver S} (f : X ⟶ Y) (τ : StandardTopology)

/- Lemma 96.17.6 (1): module lower shriek is left adjoint to module inverse image. -/

section Comparison

variable [HasWeakSheafify (Y.associatedTopology τ) AddCommGrpCat.{u + 1}]

/- Lemma 96.17.6 (2): the canonical comparison with lower shriek on abelian sheaves
is invertible. -/

end Comparison

section Exactness

variable [Functor.Faithful (toFunctor f)] [HasEqualizers X.total]

variable [HasSheafify (Y.associatedTopology τ) AddCommGrpCat.{u + 1}]

/- Lemma 96.17.6 (3): for a faithful morphism with source equalizers, module lower
shriek is exact. -/

/- Lemma 96.17.6 (4): for a faithful morphism with source equalizers, module inverse
image preserves injective objects. -/

-- The canonical objectwise consequence of preservation of injective objects.

end Exactness

end AlgebraicGeometry.GroupoidsOver
