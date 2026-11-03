/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Generators
import StacksCheckRecall

@[expose] public section

/-!
@stack 09CB

# Example 14.34.7

The bracket formulas for the polynomial `A`-algebra resolution are expressed using the canonical
`FreeAlgebra.generator`; the resolution-specific formulas are owned by
`CommRingCat.Under.PolynomialResolution`.  This chapter file only recalls those statements; in
particular, no local `T`, `η`, or `ε` notation is introduced.
-/

open CategoryTheory
open CategoryTheory.CommRingCat.Under.PolynomialResolution
open Under
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe u

noncomputable section

namespace CategoryTheory.CommRingCat.Under.PolynomialResolution

variable (A : CommRingCat.{u})
variable (B : Under A)
variable {X Y : Type u} (f : X ⟶ Y) (x : X)
variable (y : ((functor A).obj B).right)

/- The polynomial model is functorial in its variables, and the categorical free-algebra
functor agrees with it naturally. -/

/- Example 14.34.7: the comultiplication is induced by the adjunction unit. -/

/- Example 14.34.7: free-algebra maps carry universal generators to universal generators. -/

/- Example 14.34.7 (1): the outer face removes a bracket. -/

/- Example 14.34.7 (2): the inner face applies the counit inside a bracket. -/

/- Example 14.34.7 (3): the outer degeneracy adds a bracket. -/

/- Example 14.34.7 (4): the inner degeneracy applies the polynomial extension of the unit. -/

end CategoryTheory.CommRingCat.Under.PolynomialResolution
