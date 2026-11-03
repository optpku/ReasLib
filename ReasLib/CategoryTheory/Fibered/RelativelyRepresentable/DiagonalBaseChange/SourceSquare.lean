/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.Groupoids.Base
public import ReasLib.CategoryTheory.Fibered.Groupoids.UnderlyingFunctorIso
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Comparison.Equivalence
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Lift
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.ProductSlice.RightVertical

/-!
# Product-slice source square

This leaf owns the product-slice pseudo-pullback source square, its base
comparison, and its projection-level normalization API.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory
open CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback
open scoped Pseudofunctor.StrongTrans

open Limits.CategoricalPullback.ProductSlice

variable {C : Type u} [Category.{v} C]

/-! ### Product-slice source square with explicit base projection isomorphism -/
namespace FiberedCategoryOver.Groupoids.ProductSlice

section ProductSliceSourceSquare

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable [Limits.HasBinaryProducts C]
variable {U V : C}

namespace Implementation

/- Proof strategy: evaluate `FiberedCategoryOver.Groupoids.comm G` at
`(Over.map Limits.prod.fst).obj a`. -/

/- Proof strategy: evaluate `FiberedCategoryOver.Groupoids.comm G'` at
`(Over.map Limits.prod.snd).obj a`. -/

/- Proof strategy: use `IsHomLift.of_fac'` with `leftBaseObjEq` and
`rightBaseObjEq`; reduce the two equality transports by proof irrelevance. -/

end Implementation

/- Proof strategy: unfold `baseIso` and the owner/based-functor conversion APIs; the
underlying natural isomorphism is definitionally the supplied one. -/

/- Proof strategy: unfold only `sourceSquare`, then use
`FiberedCategoryOver.Groupoids.ofFunctor.p` for the apex projection. -/

namespace sourceSquare.Implementation

end sourceSquare.Implementation

end ProductSliceSourceSquare

end FiberedCategoryOver.Groupoids.ProductSlice

end CategoryTheory
