/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction of the identity-section strong transformation

This module owns the concrete naturality comparison and coherence data.  Component
computations live in `IdentitySection.Computations`.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory.BasedCategory.Inertia

open BasedCategory BasedFunctor
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace identitySection.naturalityIso

end identitySection.naturalityIso

namespace Implementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end Implementation

end CategoryTheory.BasedCategory.Inertia
