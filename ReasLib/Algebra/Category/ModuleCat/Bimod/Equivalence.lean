/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Bimod.Functor
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ordinary modules and categorical module objects

This file identifies ordinary one-sided modules with categorical module objects over the
corresponding algebra object.  The inverse functors extract the ordinary scalar action directly
from the categorical action, and the unit and counit record the resulting canonical
equivalences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

namespace Module.Bimodule

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]

namespace RightModuleFunctor.Inverse

variable (M : Bimod.RightModule (algebraMon (R := R) A))

/-- The right action of a categorical right module, read as an ordinary `Aᵐᵒᵖ`-action. -/
@[stacks 09LN "ordinary action extracted from a categorical right module"]
def smul (a : Aᵐᵒᵖ) (x : M.X) : M.X :=
  M.actRight.hom (x ⊗ₜ[R] a.unop)

/-- The scalar-action structure underlying the ordinary module extracted from a categorical
right module. -/
@[implicit_reducible, stacks 09LN "scalar action extracted from a categorical right module"]
def smulStruct : SMul Aᵐᵒᵖ M.X :=
  ⟨smul (R := R) M⟩

variable {M}
variable {N : Bimod.RightModule (algebraMon (R := R) A)}

variable (P : ModuleCat.{u} Aᵐᵒᵖ)

variable (M)

end RightModuleFunctor.Inverse

namespace RightModuleFunctor.Inverse

end RightModuleFunctor.Inverse

namespace RightModuleEquivalence

end RightModuleEquivalence

namespace LeftModuleFunctor.Inverse

variable (M : Bimod.LeftModule (algebraMon (R := R) A))

/-- The left action of a categorical left module, read as an ordinary `A`-action. -/
@[stacks 09LN "ordinary action extracted from a categorical left module"]
def smul (a : A) (x : M.X) : M.X :=
  M.actLeft.hom (a ⊗ₜ[R] x)

/-- The scalar-action structure underlying the ordinary module extracted from a categorical
left module. -/
@[implicit_reducible, stacks 09LN "scalar action extracted from a categorical left module"]
def smulStruct : SMul A M.X :=
  ⟨smul (R := R) M⟩

variable {M}
variable {N : Bimod.LeftModule (algebraMon (R := R) A)}

variable (P : ModuleCat.{u} A)

variable (M)

end LeftModuleFunctor.Inverse

namespace LeftModuleFunctor.Inverse

end LeftModuleFunctor.Inverse

namespace LeftModuleEquivalence

end LeftModuleEquivalence

end Module.Bimodule
