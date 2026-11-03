/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Algebraic.Instances
public import ReasLib.Topology.Sheaves.Pointwise.Product

/-!
# Algebraic pointwise product sheaves

This module supplies convenience forms of the pointwise-product sheaf theorem for categories
with the canonical concrete forgetful functor.  The generic construction remains in
`Pointwise.Product`, so users that carry a nonstandard algebraic functor do not acquire the
standard-instance import burden.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace TopCat.Presheaf.PointwiseProduct

variable {X : TopCat.{w}} {C : Type v} [Category.{w} C]

end TopCat.Presheaf.PointwiseProduct

end
