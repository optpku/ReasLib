/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Bimod.RelativeTensor.Functor
public import ReasLib.CategoryTheory.Adjunction.RightIso
public import ReasLib.CategoryTheory.Monoidal.Bimod.InternalHom.Linear
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.BraidedClosed
import Mathlib.Tactic.CrossRefAttribute

/-!
# Categorical relative tensor-Hom adjunctions in `ModuleCat`

This file specializes the generic relative tensor-Hom adjunction for bimodule objects to
ordinary modules.  Ordinary right `A`-modules are first realized as categorical modules; the
right adjoint is the generic relative internal Hom followed by extraction back to an ordinary
right `A`-module.  Thus the closed structure remains owned by the generic monoidal API.  As in
the underlying `ModuleCat` monoidal bridge, the rings and module carriers lie in one universe;
the concrete tensor-Hom API remains universe-polymorphic.
-/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra

noncomputable section

universe u

namespace Module.Bimodule

variable {R A B N : Type u}
variable [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable [AddCommGroup N] [Module R N] [Module A N] [Module Bᵐᵒᵖ N]
variable [IsScalarTower R A N] [IsScalarTower R Bᵐᵒᵖ N]
variable [SMulCommClass A Bᵐᵒᵖ N]

namespace InternalHom

namespace Ordinary

end Ordinary

end InternalHom

namespace RelativeTensor

namespace Ordinary

end Ordinary

end RelativeTensor

namespace InternalHom

namespace Ordinary

end Ordinary

end InternalHom

namespace TensorHom

end TensorHom

end Module.Bimodule
