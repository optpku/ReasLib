/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.Tactic.CrossRefAttribute

/-!
# Left and right modules over monoid objects

One-sided modules in a monoidal category are bimodule objects whose other acting monoid is the
tensor unit.  This file provides that minimal interface independently of balanced tensor products
and categorical flatness.
-/

@[expose] public section

universe u v

namespace CategoryTheory.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Right modules over a monoid object, modeled as bimodules from the tensor-unit monoid. -/
@[stacks 0FSA "right modules over monoid objects"]
abbrev RightModule (A : Mon C) := Bimod (Mon.trivial C) A

/-- Left modules over a monoid object, modeled as bimodules to the tensor-unit monoid. -/
@[stacks 0FSA "left modules over monoid objects"]
abbrev LeftModule (A : Mon C) := Bimod A (Mon.trivial C)

namespace RightModule

variable {A : Mon C}

end RightModule

namespace LeftModule

variable {A : Mon C}

end LeftModule

end CategoryTheory.Bimod

end
