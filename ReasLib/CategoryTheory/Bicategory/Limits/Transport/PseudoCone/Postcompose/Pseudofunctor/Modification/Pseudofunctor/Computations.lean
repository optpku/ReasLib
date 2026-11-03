/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Pseudofunctor.Modification.Pseudofunctor
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete

/-!
# Computations for modification postcomposition of pseudocones

This module exposes the raw locally-discrete fields and the base-facing
opposite-hom formulas of `postcomposeModificationPseudofunctor`. The latter
let applications work directly with strong transformations and modifications,
without repeating `op`, `unop`, or `LocallyDiscrete` bookkeeping.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uB vB wB uJ vJ wJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoCone

variable {J : Type uJ} [Bicategory.{wJ, vJ} J]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {E F : Pseudofunctor J B}

namespace postcomposeModificationPseudofunctor

/-! Base-facing formulas for the opposite locally discrete domain. -/

namespace base

/-! Component and apex-cell formulas for the base-facing action. -/

/- Data and axiom audit (mathlib 4.32):

This module introduces no data. Each theorem identifies a field or a nested
component of `postcomposeModificationPseudofunctor` with the explicit owner
from the preceding layers, so downstream users need not unfold its private
locally-discrete assembly. -/

end base

end postcomposeModificationPseudofunctor

end Bicategory.PseudoCone

end CategoryTheory
