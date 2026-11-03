/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.StrongTrans.IdentitySection.Construction

import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for the identity-section strong transformation

This leaf owns component, underlying-arrow, and packaged strong-transformation readouts.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory.BasedCategory.Inertia

open BasedCategory BasedFunctor
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace identitySection.naturalityIso

end identitySection.naturalityIso

namespace identitySection.strongTrans

end identitySection.strongTrans

end CategoryTheory.BasedCategory.Inertia
