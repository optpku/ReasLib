/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.BaseChange
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Hom
public import ReasLib.Algebra.Module.LocalizedModule.Away.Iterated.Equiv
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal-Open Gluing Attached to a Global Module

A module over a ring restricts to every member of a principal-open family.
The two restrictions to a pairwise overlap are normalized to the same direct
product localization, which supplies the canonical overlap isomorphism.

@stack 00EK
@stack 05EL
-/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra

universe u v w

noncomputable section

namespace LocalizedModule.Away

variable {R : Type u} [CommRing R]
variable {ι : Type w}

namespace PreGluing

/-- The local module on `D(f i)` obtained by localizing a global module `M`.
The universe is normalized to `max u v`, matching `ModuleCat.of` over the
localization ring. -/
@[stacks 00EK "global module principal-open local piece",
  stacks 05EL "global module principal-open local piece"]
noncomputable def ofModuleLocalModule (f : ι → R)
    (M : ModuleCat.{max u v} R) (i : ι) :
    ModuleCat.{max u v} (Localization.Away (f i)) :=
  ModuleCat.of (Localization.Away (f i))
    (LocalizedModule.Away (f i) M)

/-- The base-ring module obtained by restricting scalars on the bundled local
piece of a global module. -/
@[stacks 00EK "global module local piece restricted scalar view"]
noncomputable abbrev ofModuleLocalModuleRestrict (f : ι → R)
    (M : ModuleCat.{max u v} R) (i : ι) : ModuleCat.{max u v} R :=
  ModuleCat.of R (ofModuleLocalModule f M i)

/-- The direct canonical base-ring module on the localized carrier of a
global module. -/
@[stacks 00EK "global module local piece direct scalar view"]
noncomputable abbrev ofModuleLocalModuleDirect (f : ι → R)
    (M : ModuleCat.{max u v} R) (i : ι) : ModuleCat.{max u v} R :=
  ModuleCat.of R (LocalizedModule.Away (f i) M)

/-- The overlap module obtained by localizing the `i`-th local piece of a
global module away from a further denominator `d`. -/
@[stacks 00EK "global module principal-open overlap module"]
noncomputable def ofModuleOverlapModule (f : ι → R)
    (M : ModuleCat.{max u v} R) (i : ι) (d : R) :
    ModuleCat.{max u v} (Localization.Away d) :=
  ModuleCat.of (Localization.Away d)
    (LocalizedModule.Away d (ofModuleLocalModule f M i))

end PreGluing

namespace Gluing

end Gluing

end LocalizedModule.Away
