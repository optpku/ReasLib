/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.ProperSupport
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Category
public import Mathlib.CategoryTheory.Elements

/-! # The forgetful functor from quotients to coherent sheaves -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

-- Local declaration justification (metaprogramming implementation): Exposed categorical data uses private concrete maps and named proof laws, which Lean's module visibility requires exporting internally.
set_option backward.privateInPublic true

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

namespace QuotPoint

end QuotPoint

end AlgebraicGeometry.AlgebraicSpace.Quot
