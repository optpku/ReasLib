/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Functoriality.Map.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Comparison.Identity
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.NatTrans.HomFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Identity comparison for full-subbicategory two-fibre-product maps

The canonical isomorphism comparing the map of an identity cospan transformation with the
identity of the selected two-fibre-product apex.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open BasedCategory Bicategory ObjectProperty
open scoped Bicategory CategoryTheory.Bicategory.CospanTransform

variable {C : Type u} [Category.{v} C]

namespace TwoFibreProduct

variable
  {P : ObjectProperty
    (BasedCategory.{max v vB, max w (max u (max v vB))} C)}

variable {X₁ Y₁ S₁ : P.FullSubbicategory}

end TwoFibreProduct

end CategoryTheory
