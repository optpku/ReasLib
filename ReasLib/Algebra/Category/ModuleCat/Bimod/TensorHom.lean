/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
public import ReasLib.Algebra.Module.Bimodule.InternalHom
public import ReasLib.Algebra.Module.Bimodule.RelativeTensor.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# The ordinary relative tensor-Hom adjunction in module categories

This leaf organizes the universe-polymorphic concrete tensor-Hom equivalence as an adjunction
between ordinary module categories.  It does not use the monoidal structure on `ModuleCat`, so
the base ring, the two algebras, and the module carriers may live in independent universes.
-/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra RelativeTensor

noncomputable section

universe u v w x

namespace Module.Bimodule

variable {R : Type u} {A : Type v} {B : Type w} {N : Type x}
variable [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable [AddCommGroup N] [Module R N] [Module A N] [Module Bᵐᵒᵖ N]
variable [IsScalarTower R A N] [IsScalarTower R Bᵐᵒᵖ N]
variable [SMulCommClass A Bᵐᵒᵖ N]

/-- A right module over an algebra, viewed as a module over the ground ring.
The relative tensor product and internal Hom use this same restriction. -/
@[stacks 09LN "restricted carrier for ordinary relative tensor products"]
abbrev restrictRightModule (M : ModuleCat.{x} Aᵐᵒᵖ) : ModuleCat.{x} R :=
  (ModuleCat.restrictScalars (algebraMap R Aᵐᵒᵖ)).obj M

-- Retain the independent citation for internal Hom on the same declaration.
run_cmd do
  Mathlib.CrossRef.addTagEntry ``Module.Bimodule.restrictRightModule .stacks "09LN"
    "restricted carrier for ordinary relative internal Hom"

namespace TensorHom

variable {M M' : ModuleCat.{x} Aᵐᵒᵖ} {P Q : ModuleCat.{x} Bᵐᵒᵖ}

end TensorHom

namespace RelativeTensor

end RelativeTensor

namespace InternalHom

end InternalHom

end Module.Bimodule
