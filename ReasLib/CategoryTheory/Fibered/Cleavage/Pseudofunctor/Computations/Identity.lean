/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor.Construction

@[expose] public section

/-!
# Identity comparison of the pseudofunctor associated to a cleavage

The bicategorical identity constraint is normalized to the intrinsic unit comparison of
reindexing, both as a natural isomorphism and componentwise.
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

/- Proof strategy: unfold `mapIdOp` and `toPseudofunctor`; the pseudofunctor constructor stores
`Reindex.idIso χ U` with reversed orientation as its identity comparison. -/

/- Proof strategy: use the same normalization as the hom component and take the inverse side of
the resulting natural isomorphism. -/

end Functor.Cleavage

end CategoryTheory
