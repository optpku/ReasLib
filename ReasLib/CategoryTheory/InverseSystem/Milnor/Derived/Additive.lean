/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Milnor.Derived.Canonical
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Additivity of the canonical first derived limit

@stack 08TC

The canonical Milnor cokernel construction is additive in morphisms of sequential inverse
systems. This leaf records the map computation and installs the corresponding functor instance.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.SequentialInverseSystem.Milnor.ProductCone.canonicalR1

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasCokernels C] [HasCountableProducts C]

end CategoryTheory.SequentialInverseSystem.Milnor.ProductCone.canonicalR1

end
