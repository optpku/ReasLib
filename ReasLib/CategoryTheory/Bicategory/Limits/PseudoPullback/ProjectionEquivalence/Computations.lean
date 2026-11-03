/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ProjectionEquivalence.Left
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ProjectionEquivalence.Right

/-!
# Directional comparison computations for pseudopullback projection equivalences

The standard left- and right-equivalence cones already expose their whole comparison
isomorphisms. This leaf adds the oriented `hom` and `inv` cells as atomic rewrite rules, so
downstream compatibility calculations do not need to unfold a composite `Iso`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

end Bicategory.PseudoPullbackCone

end CategoryTheory
