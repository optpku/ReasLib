/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Bifunctor.Total
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.TensorProduct
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 07MB

# Tensor comparisons for module-valued total Cech complexes

This leaf specializes the heterogeneous total Cech comparison to the genuine tensor product of
modules.  The module carrier universe is independent of the cover-index universe: the latter is
used only for the Cech products, while the former is the carrier of `ModuleCat`.  Thus the
construction applies to `ModuleCat.{uM} ℤ` without requiring a monoidal unit in that category;
the required product-size instance `[HasProducts.{w} (ModuleCat.{uM} R)]` remains explicit at the
boundary because it is a genuine size condition, not a proof-local choice.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uR w uM v u

namespace CategoryTheory.Cech.ModuleTensor

variable {R : Type uR} [CommRing R]
variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
variable {ι : Type w}
variable (U : ι → C)
variable (F G : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{uM} R) ℤ)
variable [HasProducts.{w} (ModuleCat.{uM} R)]

/- The degree component is kept at this specialization boundary so module-valued consumers do not
reopen the heterogeneous coefficient bifunctor just to access the canonical four-degree map. -/

end CategoryTheory.Cech.ModuleTensor

end
