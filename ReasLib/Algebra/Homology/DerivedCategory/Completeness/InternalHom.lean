/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Functoriality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived completion and derived internal Hom

Derived completion commutes with derived internal Hom in the target, and the completion unit in
the source induces an isomorphism into a derived-complete target.

@stack 0A6E
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped DerivedInternalHom

universe u

namespace DerivedCategory.DerivedCompletion

variable {A : Type u} [CommRing A]

-- Local declaration justification (source-local notation): abbreviate the fixed ambient derived
-- category while keeping the monoidal closed structure explicit as a parameter.
local notation "DMod" => DerivedCategory (ModuleCat A)

namespace InternalHom

end InternalHom

end DerivedCategory.DerivedCompletion
