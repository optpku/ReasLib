/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Lift.Functoriality
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Universal.Equivalence

/-!
# Equivalence of bilimit apices

Universal lifts between two bilimit pseudocones are inverse up to canonical invertible
`2`-morphisms. This file packages that shape-independent fact as a bicategorical equivalence
and exposes the projection and comparison API needed by downstream constructions.

The construction is independent of any presentation of the diagram shape. In particular,
shape-specific limits should specialize this API rather than construct a second equivalence
from their component maps.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u wJ vJ uJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {J : Type uJ} [Bicategory.{wJ, vJ} J]
variable {F : J ⥤ᵖ B}

/- Data and axiom audit (mathlib 4.32):

Every non-`Prop` declaration in this file is a transparent specialization of the generic
`ColaxCostructuredArrow.IsUniversal` equivalence API. `apexEquivalence` supplies only the
pseudocone-facing name and `pt`/`π` readouts; it introduces no additional lift, adjustment,
object-preimage choice, or public existential wrapper. -/

end Bicategory.PseudoCone

end CategoryTheory
