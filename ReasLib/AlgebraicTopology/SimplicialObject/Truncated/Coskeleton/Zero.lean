/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import ReasLib.AlgebraicTopology.SimplexCategory.Objwise
public import ReasLib.AlgebraicTopology.SimplicialObject.Evaluation.Zero
public import ReasLib.CategoryTheory.Functor.IndexedProduct.Functoriality
public import ReasLib.CategoryTheory.Limits.Shapes.PositivePowers
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The zero coskeleton as finite self-products

For a fixed object `X`, only the nonempty finite self-products of `X` are needed to construct the
explicit zero-coskeleton model.  This object-specific layer is accompanied by its projection and
Hom-equivalence API, then compared with Mathlib's globally finite-product Cech-nerve owner.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.ZeroCoskeleton

variable {C : Type u} [Category.{v} C]

section SelfProducts

variable (X : C)
variable [HasPositivePowers X]

namespace selfProduct

end selfProduct

end SelfProducts

section Functorial

variable [∀ X : C, HasPositivePowers X]

namespace selfProduct

end selfProduct

end Functorial

section FiniteProducts

variable [HasFiniteProducts C] (X : C)

namespace cechNerve

end cechNerve

end FiniteProducts

end CategoryTheory.SimplicialObject.ZeroCoskeleton
