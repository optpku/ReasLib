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
# Construction of the forgetful strong transformation for based inertia

In a universe stable under inertia, forgetting the selected automorphism is a
strong transformation from based inertia to the identity pseudofunctor.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory.BasedCategory.Inertia

open BasedCategory BasedFunctor
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace forget.naturalityIso

end forget.naturalityIso

namespace Implementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end Implementation

end CategoryTheory.BasedCategory.Inertia
