/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
import StacksCheckRecall

/-!
# Quotients by ideal sheaves

The reusable owner constructs the sectionwise quotient presheaf explicitly and then applies
commutative-ring sheafification.  This file is a compatibility and discoverability facade.
-/

@[expose] public section

/- The quotient-sheaf comparison used in Lemma 18.28.16 (0GLY). -/

/- Source quotient objects and projections. -/

/- Quotients by ideal powers and the target-side quotient. -/

/- Uniform annihilation by an ideal power. -/
#check @SheafOfModules.RingedSite.IdealPower.IsAnnihilated

