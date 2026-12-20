/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Quotient Representatives in Abelian Categories

For a family of source objects, cokernels of their subobjects form a canonical family of strict
representatives for all quotients.  The iso-closure API lets consumers classify arbitrary epic
images without choosing kernels or cokernel comparisons in each application.
-/

open CategoryTheory.Limits

universe w t v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {alpha : Type t}

/-- The strict representatives obtained as cokernels of subobjects of a family of source
objects. -/
@[stacks 079E "quotient representatives"]
noncomputable def quotientRepresentatives (S : alpha → C) : ObjectProperty C :=
  ObjectProperty.ofObj
    (fun p : (Sigma fun a : alpha ↦ Subobject (S a)) ↦ cokernel p.2.arrow)

namespace QuotientRepresentatives

end QuotientRepresentatives

end CategoryTheory.ObjectProperty
