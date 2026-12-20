/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Bimod.Equivalence
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import ReasLib.Algebra.Category.ModuleCat.Bimod.TensorHom
public import ReasLib.CategoryTheory.Monoidal.Bimod.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ordinary relative tensor functors in `ModuleCat`

For a fixed ordinary `(A, B)`-bimodule `N`, this file compares two functors on ordinary
right `A`-modules.  The first realizes a module categorically and then applies Mathlib's
balanced tensor functor.  The second forms the explicit relative tensor quotient and realizes
its quotient-native right `B`-module structure.  Keeping the latter construction direct avoids
introducing a second ground-ring action by an additional restriction-of-scalars functor.
-/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra RelativeTensor TensorProduct

noncomputable section

universe u

namespace Module.Bimodule.RelativeTensor

variable {R A B N : Type u}
variable [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable [AddCommGroup N] [Module R N] [Module A N] [Module Bᵐᵒᵖ N]
variable [IsScalarTower R A N] [IsScalarTower R Bᵐᵒᵖ N]
variable [SMulCommClass A Bᵐᵒᵖ N]

namespace RealizationFunctor

/-- The explicit relative tensor quotient attached to an ordinary right `A`-module and the
fixed bimodule `N`. -/
@[stacks 09LN "explicit fixed-bimodule relative tensor carrier"]
abbrev product (N : Type u) [AddCommGroup N] [Module R N] [Module A N]
    [IsScalarTower R A N] (M : ModuleCat.{u} Aᵐᵒᵖ) :=
  Product (R := R) (A := A)
    (M := RightModuleFunctor.restricted (R := R) M) (N := N)

end RealizationFunctor

namespace Ordinary

end Ordinary

end Module.Bimodule.RelativeTensor

end
