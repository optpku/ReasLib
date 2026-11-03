/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

-- Import decisions:
-- * `Comma.Basic` and `CategoryOver` own the exported vertical-comma carrier and
--   fibred-category construction.
public import Mathlib.CategoryTheory.Comma.Basic
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber

/-!
# Basic construction for adjoint factorization

This leaf owns the vertical-comma carrier and the intermediate fibred category.
The two factorization legs, the identity-comparison inclusion, and its adjunction
are kept in sibling leaves.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory
open scoped Bicategory

universe u v w

namespace CategoryTheory.FiberedCategoryOver

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, w} C}

noncomputable section

namespace AdjointFactorization

/-
For `F : X ⟶ Y`, an object of the intermediate category is a vertical arrow
`y ⟶ F(x)` in `Y`. Thus the construction is the full subcategory of the comma
category `(𝟭 Y.total ↓ toFunctor F)` cut out by `IsHomLift` over an identity.
The full-subcategory presentation records the actual reusable carrier without
choosing an unrelated factorization package.
-/

/- Proof strategy: unfold `projection`; then use `ObjectProperty.ι_obj` and the object formulas
for functor composition and `Comma.fst`. -/

/- Proof strategy: unfold `projection`; then use `ObjectProperty.ι_map` and the map formulas for
functor composition and `Comma.fst`. -/

/- Proof strategy: given a base arrow into a vertical comma object, take the chosen cartesian
lifts of both endpoints. Lift the vertical comparison arrow through the source lift, package the
resulting comma square with `ObjectProperty.homMk`, and prove it strongly cartesian componentwise.
Then apply `Functor.IsFibered.of_exists_isStronglyCartesian`. -/

end AdjointFactorization

end

end CategoryTheory.FiberedCategoryOver
