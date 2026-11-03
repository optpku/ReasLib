/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor.Construction

@[expose] public section

/-!
# Composition comparison of the pseudofunctor associated to a cleavage

The bicategorical composition constraint is normalized to the intrinsic reindexing comparison,
including the flexible form over a specified composite and its cartesian factorization API.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor
open Opposite
open scoped CategoryTheory.Bicategory

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor.Cleavage

variable {p : S ⥤ C} (χ : p.Cleavage)

/- Proof strategy: unfold `mapCompOp` and `toPseudofunctor`, then normalize
`Pseudofunctor.mapComp'` at the canonical composite. -/

/- Proof strategy: use the same normalization as the hom component and take the inverse side of
the resulting natural isomorphism. -/

/- Proof strategy: eliminate `hgf`, reduce `mapCompOp'` to the cleavage composition comparison,
and apply `Reindex.specifiedCompIsoApp.hom.fac`. -/

/- Proof strategy: eliminate `hgf`, reduce `mapCompOp'` to the inverse cleavage comparison,
and apply `Reindex.specifiedCompIsoApp.inv.fac`. -/

end Functor.Cleavage

end CategoryTheory
