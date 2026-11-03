/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 07MB

# Tensor products of module presheaves

This leaf keeps the tensor product heterogeneous: the two module presheaves may have different
carrier universes, and the result lives in their maximum universe.  It deliberately uses the
universe-polymorphic `ModuleCat.TensorProduct` bifunctor rather than the monoidal structure on
`ModuleCat`, whose unit imposes a same-universe restriction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uR vF vG uC vC

namespace ModuleCat.TensorProduct.Presheaf

variable {R : Type uR} [CommRing R]
variable {C : Type uC} [Category.{vC} C]

end ModuleCat.TensorProduct.Presheaf

end
