/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.Order.Directed
public import ReasLib.AlgebraicGeometry.Scheme.Presheaf.Fiber

/-!
# Preservation of directed affine limits

This leaf owns the condition that a set-valued presheaf on schemes over a
fixed base carries directed inverse limits of affine schemes to colimits of
sets.  It is independent of a choice of site or extension construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry

namespace Scheme.Over

/-- A presheaf on `Over S` preserves directed limits of affine schemes over
`S`.  This is the canonical base-relative predicate; the absolute and
full-subcategory variants are linked to it by restriction bridges. -/
def PreservesDirectedAffineLimits (S : Scheme.{u})
    (F : (Over S)ᵒᵖ ⥤ Type v) : Prop :=
  ∀ {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : OrderDual I ⥤ Over S) (c : Cone D),
      IsLimit c →
      (∀ i : I, IsAffine (D.obj i).left) →
      IsAffine c.pt.left →
      Nonempty (IsColimit (F.mapCocone c.op))

/-! The relative limit-preservation condition is defined by applying the
absolute condition to every section fiber. -/

namespace IsLimitPreserving

end IsLimitPreserving

end Scheme.Over

namespace Scheme

/-- A set-valued presheaf on schemes preserves directed inverse limits of
affine schemes.  This is the absolute specialization of the base-relative
condition: `PreservesDirectedAffineLimits.over` restricts it to `Over S` for
any base `S`. -/
def PreservesDirectedAffineLimits (F : Scheme.{u}ᵒᵖ ⥤ Type v) : Prop :=
  ∀ {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : OrderDual I ⥤ Scheme.{u}) (c : Cone D),
      IsLimit c →
      (∀ i : I, IsAffine (D.obj i)) →
      IsAffine c.pt →
      Nonempty (IsColimit (F.mapCocone c.op))

end Scheme

end AlgebraicGeometry
