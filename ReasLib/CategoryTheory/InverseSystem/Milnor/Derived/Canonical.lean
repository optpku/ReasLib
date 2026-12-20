/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Milnor.Derived.Explicit

@[expose] public section

/-!
# Canonical First Derived Limits

This file specializes the explicit-cone Milnor cokernel construction to the product cone selected
by `HasProduct` and packages the resulting canonical construction as a functor.
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v

namespace CategoryTheory.SequentialInverseSystem.Milnor.ProductCone

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Canonical

variable [HasCokernels C]

/-- The canonical Milnor cokernel formed from the product selected by `HasProduct`. -/
@[stacks 08TC]
abbrev canonicalR1 (K : SequentialInverseSystem C) [HasProduct K.family] : C :=
  cokernel K.milnorDifferenceMap

namespace canonicalR1

/-- The canonical quotient from the selected product to `canonicalR1`. -/
abbrev π (K : SequentialInverseSystem C) [HasProduct K.family] :
    ∏ᶜ K.family ⟶ canonicalR1 K :=
  cokernel.π K.milnorDifferenceMap

/-- The morphism out of `canonicalR1` induced by a morphism from the product that annihilates
the Milnor difference map. -/
@[stacks 08TC]
abbrev desc (K : SequentialInverseSystem C) [HasProduct K.family] {Z : C}
    (f : ∏ᶜ K.family ⟶ Z) (h : K.milnorDifferenceMap ≫ f = 0) :
    canonicalR1 K ⟶ Z :=
  cokernel.desc K.milnorDifferenceMap f h

section Functor

variable [HasCountableProducts C]

end Functor

end canonicalR1

end Canonical

end CategoryTheory.SequentialInverseSystem.Milnor.ProductCone
