/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Bimod
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ordinary module categories as categorical module objects

This file promotes the concrete one-sided module bridge to functors from the ordinary module
categories.  Objects first acquire their canonical ground-ring action by restriction of scalars;
the target remains Mathlib's category of module objects over `algebraMon A`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace Module.Bimodule

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]

namespace RightModuleFunctor

/-- The ground-ring module obtained from an ordinary right `A`-module by restricting its
`Aᵐᵒᵖ`-action along `R → Aᵐᵒᵖ`. -/
@[stacks 09LN "restricted carrier of an ordinary right module"]
abbrev restricted (M : ModuleCat.{u} Aᵐᵒᵖ) : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (algebraMap R Aᵐᵒᵖ)).obj M

end RightModuleFunctor

namespace RightModuleFunctor

end RightModuleFunctor

namespace LeftModuleFunctor

/-- The ground-ring module obtained from an ordinary left `A`-module by restricting scalars along
`R → A`. -/
@[stacks 09LN "restricted carrier of an ordinary left module"]
abbrev restricted (M : ModuleCat.{u} A) : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (algebraMap R A)).obj M

end LeftModuleFunctor

namespace LeftModuleFunctor

end LeftModuleFunctor

end Module.Bimodule
