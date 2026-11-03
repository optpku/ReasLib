/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Unit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed comparison for the canonical RHom unit

This leaf is the bundled bridge from a closed presentation of canonical module `RHom` to the
minimal unit API.  The underlying degree-zero object, scalar action, tensor-unit comparison, and
single-adjunction transport remain in the lighter `RHom.Unit` owner.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open CategoryTheory.MonoidalCategory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.Unit

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat A))]

section Selected

variable [BraidedCategory (DerivedCategory (ModuleCat A))]

end Selected

end CategoryTheory.DerivedCategory.InternalHom.RHom.Unit
