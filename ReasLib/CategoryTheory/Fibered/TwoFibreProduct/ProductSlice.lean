/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.ProductSlice
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Symmetry.Swap.Construction
public import ReasLib.CategoryTheory.Fibered.InSets.Slice
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic

/-!
# Product-slice bridge for two-fibre products in groupoids

The general product-slice construction is owned by
`BasedCategory.PseudoPullback.ProductSlice`. This leaf contains only the
bridge from a two-fibre product of categories fibred in groupoids to that
general construction.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Bicategory
open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]
variable [Limits.HasBinaryProducts C]

namespace TwoFibreProduct

namespace toProductSlice

/- Proof strategy: unfold `TwoFibreProduct.toProductSlice` and use
`BasedCategory.PseudoPullback.ProductSlice.toProduct.comp_forget`. -/

namespace obj

namespace hom

end hom

end obj

namespace map

end map

end toProductSlice

end TwoFibreProduct

end CategoryTheory
