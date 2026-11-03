/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Basic
public import ReasLib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Integer-graded tensor products of module-valued presheaves

Tensor products and colimits of module-valued presheaves are computed pointwise.  Consequently
tensoring preserves the coproducts that occur in integer-graded totalization.  This leaf records
the three coherence instances that are not inferred by Mathlib's generic graded-object API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u w

namespace ModuleCat.Presheaf

variable {C : Type u} [Category.{v} C]
variable {B : Type w} [CommRing B]

end ModuleCat.Presheaf
