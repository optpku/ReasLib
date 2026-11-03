/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.HomotopyCategory.Quotient
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of the homotopy category

Pseudofunctors to locally discrete targets descend to ordinary functors, and arbitrary
pseudofunctors induce functors between homotopy categories.
-/

@[expose] public section

universe wB vB uB wC vC uC wE vE uE vD uD

namespace CategoryTheory

open scoped Bicategory

section LiftImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Bicategory.HomotopyCategory.Implementation

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {D : Type uD} [Category.{vD} D]

end Bicategory.HomotopyCategory.Implementation

namespace Bicategory.HomotopyCategory

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {D : Type uD} [Category.{vD} D]

end Bicategory.HomotopyCategory

end LiftImplementation

namespace Bicategory.HomotopyCategory

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

namespace map

variable {E : Type uE} [Bicategory.{wE, vE} E]

end map

end Bicategory.HomotopyCategory

end CategoryTheory
