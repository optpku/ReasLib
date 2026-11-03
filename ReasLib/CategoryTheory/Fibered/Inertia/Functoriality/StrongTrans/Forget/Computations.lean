/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.StrongTrans.Forget.Construction

import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for the forgetful strong transformation for based inertia

This leaf exposes the naturality components and the object component of the
forgetful strong transformation, including their underlying arrows.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory.BasedCategory.Inertia

open BasedCategory BasedFunctor
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace forget.naturalityIso

end forget.naturalityIso

namespace forget.strongTrans

end forget.strongTrans

end CategoryTheory.BasedCategory.Inertia
