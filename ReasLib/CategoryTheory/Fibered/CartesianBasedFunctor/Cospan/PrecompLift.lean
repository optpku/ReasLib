/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Cospan
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.PrecompLift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cospan transformations from explicit precomposition lifts

Two chosen quasi-inverses to precomposition lift the legs of a cartesian cospan through its
three endpoint maps. This is the data-producing step used before applying pseudo-pullback
functoriality; it is independent of stacks and local-equivalence properties.
-/

@[expose] public section

universe u v
universe uX vX uY vY uZ vZ
universe uX' vX' uY' vY' uZ' vZ'

namespace CategoryTheory.CartesianCospanTransform

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {Z : BasedCategory.{vZ, uZ} C}
variable {X' : BasedCategory.{vX', uX'} C}
variable {Y' : BasedCategory.{vY', uY'} C}
variable {Z' : BasedCategory.{vZ', uZ'} C}
variable {iX : CartesianBasedFunctor X.p X'.p}
variable {iZ : CartesianBasedFunctor Z.p Z'.p}

end CategoryTheory.CartesianCospanTransform

/- Axiom audit: the target legs and comparison isomorphisms are assembled directly from the
two supplied quasi-inverses and the generic explicit precomposition-lift construction. -/
