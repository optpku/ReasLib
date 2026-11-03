/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.LocalEquivalence
public import ReasLib.CategoryTheory.Fibered.CategoryOver.TwoFibreProduct
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.LocalEquivalence
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Fibered.Closure
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Functoriality.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local equivalences and two-fibre products of fibred categories

The heterogeneous closure theorem is owned by
`BasedCategory.PseudoPullback.cartesianMap.isLocalEquivalence`. This leaf retains its
same-universe bicategorical specialization for `LocallyInduced.TwoFibreProduct.map`, independently
of stack hypotheses.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory CategoryTheory.Bicategory.CospanTransform

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace FiberedCategoryOver.TwoFibreProduct

variable
  {X₁ Y₁ S₁ X₂ Y₂ S₂ :
    FiberedCategoryOver.{u, v, max w (max u (max v vB)), max v vB} C}

namespace map

end map

end FiberedCategoryOver.TwoFibreProduct

end CategoryTheory
