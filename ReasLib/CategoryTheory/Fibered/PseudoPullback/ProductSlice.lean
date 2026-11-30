/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Basic.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Product-slice functor for explicit pseudo-pullbacks

This leaf owns the base-level construction sending an explicit pseudo-pullback
of slice-based categories to the slice over the binary product.  It is stated
for arbitrary based categories: neither fibred-in-groupoids hypotheses nor
relative-representability data are needed for the construction.

The groupoid-specific `TwoFibreProduct.toProductSlice` bridge lives in the
two-fibre-product hierarchy and imports this neutral owner.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory

variable {C : Type u} [Category.{v} C]

section PseudoPullbackProductSlice

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable [Limits.HasBinaryProducts C]
variable {U V : C}
variable {S : BasedCategory C}
variable (F : BasedCategory.ofFunctor (Over.forget U) ⥤ᵇ S)
variable (G : BasedCategory.ofFunctor (Over.forget V) ⥤ᵇ S)

namespace BasedCategory.PseudoPullback.ProductSlice

namespace Implementation

/- Proof strategy: eliminate the stored object equalities, identify `φ.base` with the underlying
arrow of `φ.a` via `IsHomLift.eq_of_isHomLift`, and apply `Over.w φ.a`. -/

/- Proof strategy: eliminate the stored object equalities, identify `φ.base` with the underlying
arrow of `φ.b` via `IsHomLift.eq_of_isHomLift`, and apply `Over.w φ.b`. -/

/- Proof strategy: apply `Limits.prod.hom_ext`; the projection equations are `fstBaseComp` and
`sndBaseComp`. -/

/- Proof strategy: apply `Over.OverMorphism.ext`; the underlying morphism is an identity. -/

/- Proof strategy: apply `Over.OverMorphism.ext`; both sides have underlying arrow
`φ.base ≫ ψ.base`. -/

end Implementation

/- Proof strategy: apply `Functor.ext`; object and morphism components are definitionally the
stored base object and base arrow. -/

end BasedCategory.PseudoPullback.ProductSlice

end PseudoPullbackProductSlice

end CategoryTheory
