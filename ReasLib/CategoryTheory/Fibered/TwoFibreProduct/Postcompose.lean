/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Construction
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Functoriality.Map.Construction
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Functoriality.Map.Projections

/-!
# Identity-leg maps of 2-fibre products

Postcomposing a cospan in a full subbicategory of based categories with a further
1-morphism induces the comparison `H1 ×_G H2 ⟶ H1 ×_F H2`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open Bicategory
open ObjectProperty
open scoped Bicategory
open scoped CategoryTheory.Bicategory.CospanTransform

universe u v w vB

variable {C : Type u} [Category.{v} C]
variable {P : ObjectProperty
    (BasedCategory.{max v vB, max w (max u (max v vB))} C)}

variable {H1 H2 G F : P.FullSubbicategory}

namespace CategoryTheory.TwoFibreProduct

end CategoryTheory.TwoFibreProduct
