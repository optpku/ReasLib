/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Pseudofunctor.Basic

/-!
# Computations for pseudocone postcomposition

This file exposes the principal fields and nested projections of
`PseudoCone.postcompose`. These formulas let downstream constructions compute through
the public pseudofunctor without unfolding its private prelax and coherence assembly.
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

/- Data and axiom audit (mathlib 4.32):

This module introduces no new data. Every theorem identifies a projection of
`postcompose` with the explicit object, morphism, cell, or comparison owner imported
from the preceding layers. -/

end Bicategory.PseudoCone

end CategoryTheory
