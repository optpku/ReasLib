/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import ReasLib.Algebra.Module.Bimodule.Hom
public import ReasLib.CategoryTheory.Monoidal.Bimod.Module.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Algebra bimodules as bimodule objects in `ModuleCat`

This file is the bridge from the concrete algebra-bimodule interface to Mathlib's `Bimod`.
It is deliberately restricted to one universe, matching the monoidal structure on `ModuleCat`.
The concrete layer remains universe-polymorphic and does not depend on this categorical layer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

namespace Module.Bimodule

variable {R : Type u} [CommRing R]

/-- An `R`-algebra as the corresponding monoid object in `ModuleCat R`. -/
@[stacks 09LN "ordinary algebra as a module-category monoid"]
noncomputable def algebraMon (A : Type u) [Ring A] [Algebra R A] :
    Mon (ModuleCat.{u} R) :=
  (ModuleCat.monModuleEquivalenceAlgebra (R := R)).inverse.obj (AlgCat.of R A)

namespace ToBimod

variable {A B N : Type u}
variable [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable [AddCommGroup N] [Module R N]

/-- The categorical left action associated to an ordinary left algebra action. -/
def leftAction [Module A N] [IsScalarTower R A N] :
    ModuleCat.of R A ⊗ ModuleCat.of R N ⟶ ModuleCat.of R N :=
  ModuleCat.ofHom (TensorProduct.lift (Algebra.lsmul R R N).toLinearMap)

/-- The categorical right action associated to an ordinary right algebra action. -/
def rightAction [Module Bᵐᵒᵖ N] [IsScalarTower R Bᵐᵒᵖ N] :
    ModuleCat.of R N ⊗ ModuleCat.of R B ⟶ ModuleCat.of R N :=
  ModuleCat.ofHom <| TensorProduct.lift <|
    ((Algebra.lsmul R R N : Bᵐᵒᵖ →ₐ[R] Module.End R N).toLinearMap.flip).compl₂
      (MulOpposite.opLinearEquiv R).toLinearMap

end ToBimod

variable {A B N N' N'' : Type u}
variable [Ring A] [Algebra R A] [Ring B] [Algebra R B]

namespace ToRightModule

variable [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N]
variable [IsScalarTower R Aᵐᵒᵖ N]
variable [AddCommGroup N'] [Module R N'] [Module Aᵐᵒᵖ N']
variable [IsScalarTower R Aᵐᵒᵖ N']

namespace OfHom

end OfHom

end ToRightModule

namespace ToLeftModule

end ToLeftModule

namespace ToLeftModule

variable [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
variable [AddCommGroup N'] [Module R N'] [Module A N'] [IsScalarTower R A N']

namespace OfHom

end OfHom

end ToLeftModule

namespace Hom

variable [AddCommGroup N] [Module R N] [Module A N] [Module Bᵐᵒᵖ N]
variable [IsScalarTower R A N] [IsScalarTower R Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
variable [AddCommGroup N'] [Module R N'] [Module A N'] [Module Bᵐᵒᵖ N']
variable [IsScalarTower R A N'] [IsScalarTower R Bᵐᵒᵖ N'] [SMulCommClass A Bᵐᵒᵖ N']

namespace ToBimod

/-- The underlying `R`-linear map of a concrete bimodule morphism, bundled in `ModuleCat`. -/
def moduleHom (f : Hom (R := R) (A := A) (B := B) (N := N) (N' := N')) :
    ModuleCat.of R N ⟶ ModuleCat.of R N' :=
  ModuleCat.ofHom ((Hom.toRightLinearMap f).restrictScalars R)

end ToBimod

namespace OfBimod

end OfBimod

end Hom

end Module.Bimodule
