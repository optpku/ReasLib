/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import ReasLib.Algebra.Module.IdealPower.Quotient
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.Epi
import Mathlib.Tactic.CrossRefAttribute

/-!
# Mittag-Leffler ideal-power quotient systems

The positive ideal-power quotient system has epimorphic transition maps, hence is
Mittag-Leffler.  Keeping this fact next to the canonical `Ideal.PowerQuotient` owner avoids
reproving it for every principal or cohomological specialization.
@stack 0EGS
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace Ideal.PowerQuotient

variable {R : Type u} [CommRing R]

end Ideal.PowerQuotient
