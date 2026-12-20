/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

/-!
# Exactness detected by a conservative family of points

This module isolates the pointwise criterion saying that a continuous functor
has exact sheaf pullback when every composite with a point in a conservative
family is realized by a source point.
-/

@[expose] public section

open CategoryTheory Limits

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open GrothendieckTopology

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- `u` has a pointwise fiber realization from `(C, J)` along `P` when composing `u` with the
fiber functor of every point in `P` is naturally isomorphic to the fiber functor of a point of
the source site. -/
def HasPointwiseFiberRealization (u : C ⥤ D)
    (J : GrothendieckTopology C) (P : ObjectProperty (Point.{w} K)) : Prop :=
  ∀ Φ : P.FullSubcategory, ∃ Ψ : Point.{w} J, Nonempty (Ψ.fiber ≅ u ⋙ Φ.obj.fiber)

/-- The strict-equality presentation of `HasPointwiseFiberRealization`.  This is useful when a
chosen point fiber is definitionally identified with a composite; the isomorphism-valued
predicate is the invariant public interface. -/
def HasPointwiseFiberRealizationEq (u : C ⥤ D)
    (J : GrothendieckTopology C) (P : ObjectProperty (Point.{w} K)) : Prop :=
  ∀ Φ : P.FullSubcategory, ∃ Ψ : Point.{w} J, Ψ.fiber = u ⋙ Φ.obj.fiber

namespace HasPointwiseFiberRealization

variable {u : C ⥤ D} {P : ObjectProperty (Point.{w} K)}

end HasPointwiseFiberRealization

namespace HasPointwiseFiberRealizationEq

variable {u : C ⥤ D} {P : ObjectProperty (Point.{w} K)}

end HasPointwiseFiberRealizationEq

namespace HasPointwiseFiberRealization

variable {u : C ⥤ D} {P : ObjectProperty (Point.{w} K)}

end HasPointwiseFiberRealization

end CategoryTheory.Functor
