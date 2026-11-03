/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Zero.Comparison
import StacksCheckRecall

/-!
@stack 0182

# Example 14.19.1 compatibility facade

ReasLib owns the object-specific finite-self-product model of `cosk₀`, its universal property,
its canonical comparison with right Kan extension, and the bridge to Mathlib's terminal Cech
nerve.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.ZeroCoskeleton

variable {C : Type u} [Category.{v} C]

section SelfProducts

variable (X : C) [HasPositivePowers X]
variable (V : SimplicialObject C)

/- Example 14.19.1 (1): degree `n` of the explicit zero coskeleton is `X^(n + 1)`. -/

/- The explicit model is functorial, and simplex operators reindex its product projections. -/

/- The universal property can also be read componentwise through the product projections. -/

/- Example 14.19.1 (2): the explicit model represents maps out of degree zero. -/

/- The natural-in-source owner of the same universal property needs positive powers only for
the fixed target `X`. -/

section ChosenCanonical

variable [((SimplicialObject.Truncated.constZero (C := C)).obj X).HasCoskeleton]

/- The canonical right-Kan-extension classifier and comparison require only the chosen
coskeleton attached to this single coefficient object. -/

end ChosenCanonical

end SelfProducts

section CanonicalCoskeleton

variable [∀ X : C, HasPositivePowers X]
variable [SimplicialObject.Truncated.HasCoskeletons C 0]

/- Example 14.19.1, canonical companion: the explicit self-product construction is naturally
isomorphic to the zero-coskeleton obtained by right Kan extension from the constant
zero-truncated simplicial object. -/

end CanonicalCoskeleton

section FiniteProducts

variable [HasFiniteProducts C] (X : C)

end FiniteProducts

end CategoryTheory.SimplicialObject.ZeroCoskeleton
